package com.eignex.klause.localsearch

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import kotlin.math.abs

// Moves along real columns for a walk that descends a caller's score. A move follows a line: one free column with the
// columns its equations determine, two or more that slide along the rows holding them, or a random mix of the columns
// one pick visits. Linear rows and bounds limit how far the line goes, and the steps are its two ends and a geometric
// ladder between them. Everything proposed is a candidate: the probe rejects one that breaks a relation the line does
// not follow, and the walk's completion decides whether the point it reaches is a solution.
internal class RealMoves(private val state: LocalSearchState, private val support: IntArray) {
    private val problem = state.problem
    private val equations = RealEquations(state, support)
    private val segments = RealSegments(state, equations)

    private val base = SparseReals(problem.numRealVars)
    private val line = SparseReals(problem.numRealVars)
    private val change = SparseReals(problem.numRealVars)
    private val point = SparseReals(problem.numRealVars)

    // Distance the measured line can go forward and backward, and the limit that stops it there.
    private var forward = 0.0
    private var backward = 0.0
    private var forwardLimit = NO_LIMIT
    private var backwardLimit = NO_LIMIT
    private val measuredRows = IntHashSet()

    // Free columns that can make way for the line, and the limits it already slides along. Partner k moves along limit
    // k and keeps to the limits before it.
    private val pool = IntArrayList()
    private val pooled = IntHashSet()
    private val limits = IntArrayList()
    private val partners = ArrayList<PackedReals>()
    private var partnerRates = DoubleArray(INITIAL_PARTNERS)

    // Free columns the current pick has visited.
    private val visited = IntArrayList()

    fun beginPick() = visited.clear()

    // The support columns whose values a completion keeps.
    fun heldReals(): IntArray {
        val held = IntArrayList()
        for (real in support) if (equations.isHeld(real)) held.add(real)
        return held.toIntArray()
    }

    // Proposes steps that change one support column.
    fun propose(sink: MoveSink, real: Int) {
        state.checkScoringWork()
        base.clear()
        val driver = if (equations.isFree(real)) {
            visited.add(real)
            equations.addShift(base, real, 1.0)
            real
        } else driveDetermined(real)
        if (driver >= 0) explore(sink, driver, real, maxOf(1.0, abs(state.assignment.realValue(real))))
    }

    // Proposes steps that change every free column the pick visited, by amounts drawn once, which follows a ridge
    // that no single column runs along.
    fun proposeTogether(sink: MoveSink) {
        if (visited.size < 2) return
        base.clear()
        for (i in 0 until visited.size) {
            state.checkScoringWork()
            val real = visited[i]
            val value = state.assignment.realValue(real)
            val lower = problem.realLower[real]
            val upper = problem.realUpper[real]
            val width = minOf(upper - lower, maxOf(1.0, abs(value)))
            val drawn = (2.0 * state.rng.nextDouble() - 1.0) * width
            // A column at a bound can only leave it, and a mixed line that heads out would go nowhere.
            val shift = if (value <= lower) abs(drawn) else if (value >= upper) -abs(drawn) else drawn
            if (shift != 0.0) equations.addShift(base, real, shift)
        }
        explore(sink, driver = -1, real = -1, scale = 1.0)
    }

    // A determined column moves when a free one that determines it does.
    private fun driveDetermined(real: Int): Int {
        var driver = -1
        var slopeOfDriver = 0.0
        var seen = 0
        equations.forEachFree(real) { free, slope ->
            seen++
            if (state.rng.nextInt(seen) == 0) {
                driver = free
                slopeOfDriver = slope
            }
        }
        if (driver >= 0) equations.addShift(base, driver, 1.0 / slopeOfDriver)
        return driver
    }

    // Steps along base both ways, and past a limit that stops it at once. The free column driver keeps its part in the
    // line, and scale is a length that counts as an ordinary step.
    private fun explore(sink: MoveSink, driver: Int, real: Int, scale: Double) {
        load(1.0)
        val least = BLOCKED * scale
        measure()
        val ahead = if (forward <= least) forwardLimit else NO_LIMIT
        val behind = if (backward <= least) backwardLimit else NO_LIMIT
        climb(sink, if (ahead == NO_LIMIT) forward else 0.0, if (behind == NO_LIMIT) backward else 0.0, scale)
        if (ahead != NO_LIMIT) pass(sink, ahead, driver, real, 1.0, scale)
        if (behind != NO_LIMIT) pass(sink, behind, driver, real, -1.0, scale)
    }

    private fun load(sign: Double) {
        line.clear()
        line.addScaled(base, sign)
    }

    // Finds a way past limit for base taken in the direction of sign.
    private fun pass(sink: MoveSink, limit: Int, driver: Int, real: Int, sign: Double, scale: Double) {
        if (real >= 0 && limitedByUnread(limit)) {
            val segment = segments.reach(real, sign > 0.0, OPEN_REACH * scale)
            if (segment != null) {
                line.clear()
                val length = abs(segment.values[0])
                // Only free columns carry over, so the determined ones meet their equations to rounding.
                for (i in segment.reals.indices) {
                    val moved = segment.values[i] / length
                    if (moved != 0.0 && equations.isFree(segment.reals[i])) {
                        equations.addShift(line, segment.reals[i], moved)
                    }
                }
                measure()
                if (forward > BLOCKED * scale) {
                    climb(sink, forward, 0.0, scale)
                    return
                }
            }
        }
        load(sign)
        if (slide(limit, driver, scale)) climb(sink, forward, 0.0, scale)
    }

    // Turns the line along the limits that stop it by moving other free columns against each. False when none can
    // make way. Every round spends one of them.
    private fun slide(first: Int, driver: Int, scale: Double): Boolean {
        pool.clear()
        pooled.clear()
        limits.clear()
        partners.clear()
        if (driver >= 0) pooled.add(driver)
        var limit = first
        while (true) {
            state.checkScoringWork()
            forEachColumn(limit) { real ->
                equations.forEachFree(real) { free, _ -> if (pooled.add(free)) pool.add(free) }
            }
            if (!turn(limit)) return false
            measure()
            if (forwardLimit == NO_LIMIT && line.largest == 0.0) return false
            if (forward > BLOCKED * scale) return true
            limit = forwardLimit
        }
    }

    // Adds the partner that stops the line from approaching limit. The search starts at a random one, so repeated
    // picks slide along different pairs.
    private fun turn(limit: Int): Boolean {
        val approach = rate(limit, line)
        val candidates = pool.size
        if (candidates == 0) return false
        val start = state.rng.nextInt(candidates)
        for (offset in 0 until candidates) {
            state.checkScoringWork()
            val index = (start + offset) % candidates
            val free = pool[index]
            change.clear()
            equations.addShift(change, free, 1.0)
            for (k in 0 until limits.size) {
                val drift = rate(limits[k], change)
                if (drift != 0.0) change.addScaled(partners[k], -drift / partnerRates[k])
            }
            val partnerRate = rate(limit, change)
            if (abs(partnerRate) <= PARALLEL * change.largest) continue
            val step = -approach / partnerRate
            val value = state.assignment.realValue(free)
            val atBound = if (step > 0.0) value >= problem.realUpper[free] else value <= problem.realLower[free]
            if (atBound) continue
            line.addScaled(change, step)
            if (partners.size == partnerRates.size) partnerRates = partnerRates.copyOf(2 * partnerRates.size)
            partnerRates[partners.size] = partnerRate
            limits.add(limit)
            partners.add(change.pack())
            pool.removeAtSwap(index)
            return true
        }
        return false
    }

    // Finds how far the line goes each way before it meets a bound or a linear row.
    private fun measure() {
        forward = Double.POSITIVE_INFINITY
        backward = Double.POSITIVE_INFINITY
        forwardLimit = NO_LIMIT
        backwardLimit = NO_LIMIT
        measuredRows.clear()
        val negligible = PARALLEL * line.largest
        for (i in 0 until line.size) {
            val real = line.columnAt(i)
            val rate = line[real]
            if (abs(rate) <= negligible) continue
            state.checkScoringWork()
            val value = state.assignment.realValue(real)
            limit(rate, problem.realUpper[real] - value, value - problem.realLower[real], 2 * real)
            for (factorId in state.projection.realOccurrences[real]) {
                if (!measuredRows.add(factorId)) continue
                val row = equations.rowOf(factorId) ?: continue
                if (row.fixesSum(state)) continue
                state.checkScoringWork()
                var sum = 0.0
                var size = 0.0
                for (k in row.realColumns.indices) {
                    val term = row.realWeights[k] * line[row.realColumns[k]]
                    sum += term
                    size += abs(term)
                }
                if (abs(sum) <= PARALLEL * size) continue
                limit(
                    sum, row.room(state, factorId, rising = true), row.room(state, factorId, rising = false),
                    2 * (problem.numRealVars + factorId),
                )
            }
        }
    }

    // Limit code is a bound or a row, and the one after it is the same on its rising side.
    private fun limit(rate: Double, rise: Double, fall: Double, code: Int) {
        val ahead = maxOf(0.0, if (rate > 0.0) rise else fall) / abs(rate)
        val behind = maxOf(0.0, if (rate > 0.0) fall else rise) / abs(rate)
        if (ahead < forward) {
            forward = ahead
            forwardLimit = if (rate > 0.0) code + 1 else code
        }
        if (behind < backward) {
            backward = behind
            backwardLimit = if (rate > 0.0) code else code + 1
        }
    }

    // How fast a shift approaches a limit.
    private fun rate(limit: Int, shift: SparseReals): Double {
        val subject = limit / 2
        val rising = if (subject < problem.numRealVars) shift[subject] else {
            val row = checkNotNull(equations.rowOf(subject - problem.numRealVars))
            var sum = 0.0
            for (k in row.realColumns.indices) sum += row.realWeights[k] * shift[row.realColumns[k]]
            sum
        }
        return if (limit % 2 == 1) rising else -rising
    }

    private inline fun forEachColumn(limit: Int, action: (real: Int) -> Unit) {
        val subject = limit / 2
        if (subject < problem.numRealVars) action(subject)
        else checkNotNull(equations.rowOf(subject - problem.numRealVars)).realColumns.forEach(action)
    }

    // Whether a column the score does not read could make way at the limit.
    private fun limitedByUnread(limit: Int): Boolean {
        var found = false
        forEachColumn(limit) { real ->
            equations.forEachFree(real) { free, _ -> if (!equations.isSupported(free)) found = true }
        }
        return found
    }

    // Steps at both ends of the line and at geometrically shrinking lengths between them.
    private fun climb(sink: MoveSink, ahead: Double, behind: Double, scale: Double) {
        if (ahead.isFinite() && ahead > 0.0) step(sink, ahead)
        if (behind.isFinite() && behind > 0.0) step(sink, -behind)
        val open = OPEN_REACH * scale
        val span = (if (ahead.isFinite()) ahead else open) + (if (behind.isFinite()) behind else open)
        val shortest = SHORTEST_STEP * minOf(span, scale)
        if (shortest <= 0.0) return
        var length = minOf(span, Double.MAX_VALUE) / 2
        while (length >= shortest) {
            if (length < ahead) step(sink, length)
            if (length < behind) step(sink, -length)
            length /= STEP_RATIO
        }
    }

    private fun step(sink: MoveSink, length: Double) {
        state.checkScoringWork()
        point.clear()
        for (i in 0 until line.size) {
            val real = line.columnAt(i)
            val shift = length * line[real]
            if (shift == 0.0) continue
            val value = state.assignment.realValue(real) + shift
            point[real] = value
            if (!equations.isFree(real)) continue
            point[real] = withinBounds(real, value)
            if (point[real].isNaN()) return
        }
        if (!equations.settle(point)) return
        var changed = 0
        var last = -1
        for (i in 0 until point.size) {
            val real = point.columnAt(i)
            // An exact zero has no sign.
            val value = withinBounds(real, point[real]) + 0.0
            if (!value.isFinite()) return
            point[real] = value
            if (value != state.assignment.realValue(real)) {
                changed++
                last = real
            }
        }
        if (changed == 0) return
        if (changed == 1) {
            sink.addRealSet(last, point[last])
            return
        }
        val parts = ArrayList<Move>(changed)
        for (i in 0 until point.size) {
            val real = point.columnAt(i)
            if (point[real] != state.assignment.realValue(real)) parts.add(Move.RealSet(real, point[real]))
        }
        sink.addCompound(parts)
    }

    // The value, moved onto a bound it passes by rounding alone, or NaN when it lies outside.
    private fun withinBounds(real: Int, value: Double): Double {
        val lower = problem.realLower[real]
        val upper = problem.realUpper[real]
        return when {
            value in lower..upper -> value
            value > upper && value - upper <= BOUND_ROUNDING * maxOf(1.0, abs(upper)) -> upper
            value < lower && lower - value <= BOUND_ROUNDING * maxOf(1.0, abs(lower)) -> lower
            else -> Double.NaN
        }
    }

    private companion object {
        const val NO_LIMIT = -1
        const val INITIAL_PARTNERS = 4

        // Ordinary steps an open side reaches in one move.
        const val OPEN_REACH = 8.0
        const val STEP_RATIO = 4.0
        const val SHORTEST_STEP = 1e-8

        // Share of an ordinary step below which a line goes nowhere.
        const val BLOCKED = 1e-12

        // Relative size below which a rate is rounding and the line runs parallel to a limit.
        const val PARALLEL = 1e-12
        const val BOUND_ROUNDING = 1e-12
    }
}
