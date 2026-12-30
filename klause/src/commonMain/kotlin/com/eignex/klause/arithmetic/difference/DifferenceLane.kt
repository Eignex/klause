package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus

// What one edge did to a shortest-path query. `Undecided` is a sum outside `Long` or a negative reduced weight.
internal enum class DifferenceOffer { Improved, Rejected, Undecided }

// The numbers of a difference engine in one representation: edge weights, node potentials and the sums over them.
// Each is a pair `(value, eps)` standing for `value + eps * delta` with an arbitrarily small `delta > 0`, ordered
// lexicographically. The latest reduced weight, sum and limit stay in fields, which keeps a step over an edge free of
// allocation in the `Long` lane. An operation that answers false met a sum outside `Long` and leaves no result.
@Suppress("TooManyFunctions")
internal sealed class DifferenceLane(protected var strict: BooleanArray, val potentialEps: LongArray) {
    protected var reducedEps = 0L
    protected var sumEps = 0L
    protected var limitEps = 0L

    abstract val exact: Boolean

    // One step of the lane's values in the unit of the source.
    abstract val unit: BigFraction

    // Zeroes the sum and the limit.
    fun clear() {
        sumEps = 0L
        limitEps = 0L
        clearValues()
    }

    // `potential(from) + weight(edge) - potential(to)`, which a feasible potential keeps non-negative on active edges.
    fun reduce(edge: Int, from: Int, to: Int, accounting: WorkMeter?): Boolean =
        reduceEps(edge, from, to) && reduceValue(edge, from, to, accounting)

    fun reducedIsNegative(): Boolean = isNegative(reducedSign(), reducedEps)

    fun reducedIsZero(): Boolean = reducedEps == 0L && reducedSign() == 0

    fun isTight(edge: Int, from: Int, to: Int, accounting: WorkMeter?): Boolean =
        reduceEps(edge, from, to) && reducedEps == 0L && reduceValue(edge, from, to, accounting) && reducedSign() == 0

    // Sets the sum to the distance of `node` plus the reduced weight.
    fun extend(paths: DifferencePathScratch, node: Int, accounting: WorkMeter?): Boolean {
        val distance = paths.distanceEps[node]
        sumEps = distance + reducedEps
        return !addOverflows(distance, reducedEps) && extendValue(paths, node, accounting)
    }

    // Adds the weight of `edge` itself to the sum. The eps parts count edges and stay far inside `Long`.
    fun addWeight(edge: Int, accounting: WorkMeter?): Boolean {
        sumEps += weightEps(edge)
        return addWeightValue(edge, accounting)
    }

    fun sumIsNegative(): Boolean = isNegative(sumSign(), sumEps)

    // Lowers the distance of `to` to the path through `from` and `edge` when that is shorter and, for a `bounded`
    // query, below the limit.
    @Suppress("LongParameterList")
    fun offer(
        edge: Int,
        from: Int,
        to: Int,
        paths: DifferencePathScratch,
        bounded: Boolean,
        accounting: WorkMeter?,
    ): DifferenceOffer {
        if (!reduce(edge, from, to, accounting) || reducedIsNegative() || !extend(paths, from, accounting)) {
            return DifferenceOffer.Undecided
        }
        val shorter = (!bounded || isLess(compareSumToLimit(), sumEps, limitEps)) &&
            (!paths.reached(to) || isLess(compareSumToDistance(paths, to), sumEps, paths.distanceEps[to]))
        if (!shorter) return DifferenceOffer.Rejected
        storeSum(paths, to)
        paths.distanceEps[to] = sumEps
        return DifferenceOffer.Improved
    }

    // Moves every node by its distance less the limit. The sums are checked first, so false moves none of them.
    fun shift(nodes: IntArrayList, paths: DifferencePathScratch, accounting: WorkMeter?): Boolean {
        for (i in 0 until nodes.size) {
            val node = nodes[i]
            val step = paths.distanceEps[node] - limitEps
            if (addOverflows(limitEps, step) || addOverflows(potentialEps[node], step)) return false
            if (!shiftFits(node, paths)) return false
        }
        for (i in 0 until nodes.size) {
            val node = nodes[i]
            shiftValue(node, paths, accounting)
            potentialEps[node] += paths.distanceEps[node] - limitEps
        }
        return true
    }

    // Moves the potentials together so that they lie around zero, which preserves every difference.
    fun recenter(): Boolean {
        val shift = midpointOrNull(potentialEps) ?: return false
        if (!recenterValues()) return false
        for (node in potentialEps.indices) potentialEps[node] -= shift
        return true
    }

    // Raises the limit to the negated reduced weight when that is higher.
    abstract fun raiseLimit(): Boolean

    // Raises the limit saved on `paths` to the negated reduced weight when that is higher.
    fun raiseLimitInto(paths: DifferencePathScratch): Boolean =
        reducedEps != Long.MIN_VALUE && raiseLimitValueInto(paths)

    // Restores the lane's active pruning limit from `paths`.
    fun restoreLimitFrom(paths: DifferencePathScratch) {
        limitEps = paths.limitEps
        restoreLimitValueFrom(paths)
    }

    // Both components must match. Check the cheaper mismatch first in each lane.
    abstract fun matchesDisequalityBound(from: Int, to: Int, index: Int): Boolean

    // Scans active disequality chains over `sccNodes[nodePos until sccEnd)` across unmetered steps
    // while each entry stays consistent with the current SCCs and potentials.
    // Returns packed `(nextNodePos shl 32) or (nextDiseq and 0xFFFF_FFFF)`.
    @Suppress("LongParameterList")
    abstract fun advanceConsistentSccDisequalities(
        scc: Int,
        sccEnd: Int,
        nodePos: Int,
        diseq: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        sccNodes: IntArray,
        activeDiseqBySourceHead: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Long

    // Scans one node's active disequality chain from `start` across unmetered steps while each entry
    // stays consistent with the current SCCs and potentials. Returns the first unchecked or matching entry, or -1.
    @Suppress("LongParameterList")
    abstract fun advanceConsistentDisequalityChain(
        source: Int,
        scc: Int,
        start: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Int

    // Scans `activeDiseq[start until end)` across unmetered steps while each entry stays consistent
    // with the current SCCs and potentials. Returns the first unchecked or matching index.
    @Suppress("LongParameterList")
    abstract fun advanceConsistentActiveDisequalities(
        start: Int,
        end: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        activeDiseq: IntArrayList,
        diseqSource: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Int

    // `potential(node) - potential(base)` in the unit of the source, without its eps.
    abstract fun difference(node: Int, base: Int): BigFraction

    // Work of one sum of `a` and `b` beyond the step that takes it.
    abstract fun work(a: BigFraction, b: BigFraction): Long

    // The lane that continues from these potentials without a range, or null when this one has none.
    abstract fun promoted(
        edgeCount: Int,
        strict: BooleanArray,
        exactEdgeBound: (Int) -> BigFraction,
        exactDiseqBound: (Int) -> BigFraction,
    ): DifferenceLane?

    abstract fun appendEdge(index: Int, bound: BigFraction, newStrict: BooleanArray, room: Long): Boolean

    abstract fun appendDisequality(index: Int, bound: BigFraction, room: Long): Boolean

    protected abstract fun clearValues()
    protected abstract fun reduceValue(edge: Int, from: Int, to: Int, accounting: WorkMeter?): Boolean
    protected abstract fun reducedSign(): Int
    protected abstract fun extendValue(paths: DifferencePathScratch, node: Int, accounting: WorkMeter?): Boolean
    protected abstract fun addWeightValue(edge: Int, accounting: WorkMeter?): Boolean
    protected abstract fun sumSign(): Int
    protected abstract fun compareSumToLimit(): Int
    protected abstract fun compareSumToDistance(paths: DifferencePathScratch, node: Int): Int
    protected abstract fun storeSum(paths: DifferencePathScratch, node: Int)
    protected abstract fun shiftFits(node: Int, paths: DifferencePathScratch): Boolean
    protected abstract fun shiftValue(node: Int, paths: DifferencePathScratch, accounting: WorkMeter?)
    protected abstract fun recenterValues(): Boolean
    protected abstract fun raiseLimitValueInto(paths: DifferencePathScratch): Boolean
    protected abstract fun restoreLimitValueFrom(paths: DifferencePathScratch)

    private fun weightEps(edge: Int): Long = if (strict[edge]) -1L else 0L

    private fun reduceEps(edge: Int, from: Int, to: Int): Boolean {
        val weight = weightEps(edge)
        reducedEps = potentialEps[from] + weight - potentialEps[to]
        return !addOverflows(potentialEps[from], weight) && !addOverflows(potentialEps[to], reducedEps)
    }
}

// Values as multiples of `1 / denominator`.
internal class LongDifferenceLane(
    scale: DifferenceLongScale,
    strict: BooleanArray,
    potentialEps: LongArray,
    val potential: LongArray,
) : DifferenceLane(strict, potentialEps) {
    internal var weights = scale.edgeWeights
        private set
    private val denominator = scale.denominator
    private var disequalityBounds = scale.disequalityBounds
    private var allDisequalityBoundsZero = scale.disequalityBounds.all { it == 0L }
    private var reduced = 0L
    private var sum = 0L
    private var limit = 0L

    override val exact: Boolean get() = false
    override val unit: BigFraction get() = BigFraction.of(1L, denominator)

    override fun raiseLimit(): Boolean {
        if (reduced == Long.MIN_VALUE || reducedEps == Long.MIN_VALUE) return false
        if (isLess(limit.compareTo(-reduced), limitEps, -reducedEps)) {
            limit = -reduced
            limitEps = -reducedEps
        }
        return true
    }

    override fun raiseLimitValueInto(paths: DifferencePathScratch): Boolean {
        if (reduced == Long.MIN_VALUE) return false
        if (isLess(paths.longLimit.compareTo(-reduced), paths.limitEps, -reducedEps)) {
            paths.longLimit = -reduced
            paths.limitEps = -reducedEps
        }
        return true
    }

    override fun restoreLimitValueFrom(paths: DifferencePathScratch) {
        limit = paths.longLimit
    }

    override fun matchesDisequalityBound(from: Int, to: Int, index: Int): Boolean {
        val bound = disequalityBounds[index]
        val source = potential[from]
        return source + bound == potential[to] && !addOverflows(source, bound) &&
            potentialEps[to] == potentialEps[from]
    }

    @Suppress("LongParameterList")
    override fun advanceConsistentSccDisequalities(
        scc: Int,
        sccEnd: Int,
        nodePos: Int,
        diseq: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        sccNodes: IntArray,
        activeDiseqBySourceHead: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Long {
        val budget = stop.unmeteredSteps()
        if (budget <= 0 || nodePos >= sccEnd) return packSccCursor(nodePos, diseq)
        return when {
            hasStrictEdge -> advanceSccStrict(
                scc, sccEnd, nodePos, diseq, budget, sccId, sccNodes,
                activeDiseqBySourceHead, activeDiseqBySourceNext, diseqTarget, stop,
            )
            allDisequalityBoundsZero -> advanceSccZeroBounds(
                scc, sccEnd, nodePos, diseq, budget, sccId, sccNodes,
                activeDiseqBySourceHead, activeDiseqBySourceNext, diseqTarget, stop,
            )
            else -> advanceSccNonStrict(
                scc, sccEnd, nodePos, diseq, budget, sccId, sccNodes,
                activeDiseqBySourceHead, activeDiseqBySourceNext, diseqTarget, stop,
            )
        }
    }

    @Suppress("LongParameterList")
    private fun advanceSccZeroBounds(
        scc: Int,
        sccEnd: Int,
        nodePos: Int,
        diseq: Int,
        budget: Int,
        sccId: IntArray,
        sccNodes: IntArray,
        activeDiseqBySourceHead: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Long {
        val potential = this.potential
        var pos = nodePos
        var d = diseq
        var remaining = budget
        while (pos < sccEnd && remaining > 0) {
            val source = sccNodes[pos]
            if (d < 0) {
                val head = activeDiseqBySourceHead[source]
                if (head < 0) {
                    pos++
                    remaining--
                    continue
                }
                d = head
            }
            val sourcePotential = potential[source]
            while (d >= 0 && remaining > 0) {
                val target = diseqTarget[d]
                if (potential[target] == sourcePotential && sccId[target] == scc) break
                d = activeDiseqBySourceNext[d]
                remaining--
            }
            if (d >= 0) break
            pos++
        }
        if (budget != remaining) stop.consumeUnmeteredSteps(budget - remaining)
        return packSccCursor(pos, d)
    }

    @Suppress("LongParameterList")
    private fun advanceSccNonStrict(
        scc: Int,
        sccEnd: Int,
        nodePos: Int,
        diseq: Int,
        budget: Int,
        sccId: IntArray,
        sccNodes: IntArray,
        activeDiseqBySourceHead: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Long {
        val potential = this.potential
        val bounds = this.disequalityBounds
        var pos = nodePos
        var d = diseq
        var remaining = budget
        while (pos < sccEnd && remaining > 0) {
            val source = sccNodes[pos]
            if (d < 0) {
                val head = activeDiseqBySourceHead[source]
                if (head < 0) {
                    pos++
                    remaining--
                    continue
                }
                d = head
            }
            val sourcePotential = potential[source]
            while (d >= 0 && remaining > 0) {
                val target = diseqTarget[d]
                if (sccId[target] == scc && matchesScaledBound(sourcePotential, potential[target], bounds[d])) break
                d = activeDiseqBySourceNext[d]
                remaining--
            }
            if (d >= 0) break
            pos++
        }
        if (budget != remaining) stop.consumeUnmeteredSteps(budget - remaining)
        return packSccCursor(pos, d)
    }

    @Suppress("LongParameterList")
    private fun advanceSccStrict(
        scc: Int,
        sccEnd: Int,
        nodePos: Int,
        diseq: Int,
        budget: Int,
        sccId: IntArray,
        sccNodes: IntArray,
        activeDiseqBySourceHead: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Long {
        val potential = this.potential
        val bounds = this.disequalityBounds
        val eps = this.potentialEps
        var pos = nodePos
        var d = diseq
        var remaining = budget
        while (pos < sccEnd && remaining > 0) {
            val source = sccNodes[pos]
            if (d < 0) {
                val head = activeDiseqBySourceHead[source]
                if (head < 0) {
                    pos++
                    remaining--
                    continue
                }
                d = head
            }
            val sourcePotential = potential[source]
            val sourceEps = eps[source]
            while (d >= 0 && remaining > 0) {
                val target = diseqTarget[d]
                if (sccId[target] == scc &&
                    matchesScaledBound(sourcePotential, potential[target], bounds[d]) &&
                    eps[target] == sourceEps
                ) {
                    break
                }
                d = activeDiseqBySourceNext[d]
                remaining--
            }
            if (d >= 0) break
            pos++
        }
        if (budget != remaining) stop.consumeUnmeteredSteps(budget - remaining)
        return packSccCursor(pos, d)
    }

    @Suppress("LongParameterList")
    override fun advanceConsistentDisequalityChain(
        source: Int,
        scc: Int,
        start: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Int {
        val budget = stop.unmeteredSteps()
        if (budget <= 0 || start < 0) return start
        val potential = this.potential
        val bounds = this.disequalityBounds
        val eps = this.potentialEps
        val sourcePotential = potential[source]
        val sourceEps = if (hasStrictEdge) eps[source] else 0L
        var d = start
        var remaining = budget
        while (d >= 0 && remaining > 0) {
            val target = diseqTarget[d]
            if (sccId[target] == scc &&
                matchesScaledBound(sourcePotential, potential[target], bounds[d]) &&
                (!hasStrictEdge || eps[target] == sourceEps)
            ) {
                break
            }
            d = activeDiseqBySourceNext[d]
            remaining--
        }
        if (budget != remaining) stop.consumeUnmeteredSteps(budget - remaining)
        return d
    }

    @Suppress("LongParameterList", "CyclomaticComplexMethod")
    override fun advanceConsistentActiveDisequalities(
        start: Int,
        end: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        activeDiseq: IntArrayList,
        diseqSource: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Int {
        val budget = stop.unmeteredSteps()
        if (budget <= 0 || start >= end) return start
        val limit = start + minOf(end - start, budget)
        val potential = this.potential
        var pos = start
        if (!hasStrictEdge && allDisequalityBoundsZero) {
            while (pos < limit) {
                val d = activeDiseq[pos]
                val s = diseqSource[d]
                val t = diseqTarget[d]
                if (potential[s] == potential[t] && sccId[s] == sccId[t]) break
                pos++
            }
        } else if (!hasStrictEdge) {
            val bounds = this.disequalityBounds
            while (pos < limit) {
                val d = activeDiseq[pos]
                val s = diseqSource[d]
                val t = diseqTarget[d]
                if (sccId[s] == sccId[t] && matchesScaledBound(potential[s], potential[t], bounds[d])) break
                pos++
            }
        } else {
            val bounds = this.disequalityBounds
            val eps = this.potentialEps
            while (pos < limit) {
                val d = activeDiseq[pos]
                val s = diseqSource[d]
                val t = diseqTarget[d]
                if (sccId[s] == sccId[t] &&
                    matchesScaledBound(potential[s], potential[t], bounds[d]) &&
                    eps[s] == eps[t]
                ) {
                    break
                }
                pos++
            }
        }
        if (pos > start) stop.consumeUnmeteredSteps(pos - start)
        return pos
    }

    override fun difference(node: Int, base: Int): BigFraction {
        val value = potential[node] - potential[base]
        return if (!addOverflows(potential[base], value)) {
            BigFraction.of(value, denominator)
        } else {
            BigFraction.of(bigIntOf(potential[node]) - bigIntOf(potential[base]), bigIntOf(denominator))
        }
    }

    override fun work(a: BigFraction, b: BigFraction): Long = 0L

    override fun promoted(
        edgeCount: Int,
        strict: BooleanArray,
        exactEdgeBound: (Int) -> BigFraction,
        exactDiseqBound: (Int) -> BigFraction,
    ): DifferenceLane = ExactDifferenceLane(
        edgeCount,
        exactEdgeBound,
        exactDiseqBound,
        strict,
        potentialEps,
        Array(potential.size) { BigFraction.of(potential[it], denominator) },
    )

    override fun appendEdge(index: Int, bound: BigFraction, newStrict: BooleanArray, room: Long): Boolean {
        val scaled = scaleBoundOrNull(bound, denominator, room) ?: return false
        strict = newStrict
        if (index >= weights.size) weights = weights.copyOf(maxOf(index + 1, weights.size * 2))
        weights[index] = scaled
        return true
    }

    override fun appendDisequality(index: Int, bound: BigFraction, room: Long): Boolean {
        val scaled = scaleBoundOrNull(bound, denominator, room) ?: return false
        if (index >= disequalityBounds.size) {
            disequalityBounds = disequalityBounds.copyOf(maxOf(index + 1, disequalityBounds.size * 2))
        }
        disequalityBounds[index] = scaled
        if (scaled != 0L) allDisequalityBoundsZero = false
        return true
    }

    override fun clearValues() {
        sum = 0L
        limit = 0L
    }

    override fun reduceValue(edge: Int, from: Int, to: Int, accounting: WorkMeter?): Boolean {
        val weight = weights[edge]
        reduced = potential[from] + weight - potential[to]
        return !addOverflows(potential[from], weight) && !addOverflows(potential[to], reduced)
    }

    override fun reducedSign(): Int = reduced.compareTo(0L)

    override fun extendValue(paths: DifferencePathScratch, node: Int, accounting: WorkMeter?): Boolean {
        val distance = paths.longDistance[node]
        sum = distance + reduced
        return !addOverflows(distance, reduced)
    }

    override fun addWeightValue(edge: Int, accounting: WorkMeter?): Boolean {
        val prior = sum
        sum = prior + weights[edge]
        return !addOverflows(prior, weights[edge])
    }

    override fun sumSign(): Int = sum.compareTo(0L)
    override fun compareSumToLimit(): Int = sum.compareTo(limit)
    override fun compareSumToDistance(paths: DifferencePathScratch, node: Int): Int =
        sum.compareTo(paths.longDistance[node])

    override fun storeSum(paths: DifferencePathScratch, node: Int) {
        paths.longDistance[node] = sum
    }

    override fun shiftFits(node: Int, paths: DifferencePathScratch): Boolean {
        val step = paths.longDistance[node] - limit
        return !addOverflows(limit, step) && !addOverflows(potential[node], step)
    }

    override fun shiftValue(node: Int, paths: DifferencePathScratch, accounting: WorkMeter?) {
        potential[node] += paths.longDistance[node] - limit
    }

    override fun recenterValues(): Boolean {
        val shift = midpointOrNull(potential) ?: return false
        for (node in potential.indices) potential[node] -= shift
        return true
    }
}

// Rational values without a range; every sum is charged by the size of its operands.
internal class ExactDifferenceLane(
    edgeCount: Int,
    exactEdgeBound: (Int) -> BigFraction,
    private val exactDiseqBound: (Int) -> BigFraction,
    strict: BooleanArray,
    potentialEps: LongArray,
    private val potential: Array<BigFraction>,
) : DifferenceLane(strict, potentialEps) {
    private var weights = Array(edgeCount) { exactEdgeBound(it) }

    // Each edge has a fixed weight. Shifts replace immutable potentials, so their identities
    // validate the rational part across path searches even when the eps parts change.
    private var reducedFrom = arrayOfNulls<BigFraction>(weights.size)
    private var reducedTo = arrayOfNulls<BigFraction>(weights.size)
    private var reducedWeights = Array(weights.size) { BigFraction.ZERO }
    private var reduced = BigFraction.ZERO
    private var sum = BigFraction.ZERO
    private var limit = BigFraction.ZERO

    override val exact: Boolean get() = true
    override val unit: BigFraction get() = BigFraction.ONE

    override fun raiseLimit(): Boolean {
        if (reducedEps == Long.MIN_VALUE) return false
        val negated = reduced.negated()
        if (isLess(limit.compareTo(negated), limitEps, -reducedEps)) {
            limit = negated
            limitEps = -reducedEps
        }
        return true
    }

    override fun raiseLimitValueInto(paths: DifferencePathScratch): Boolean {
        val negated = reduced.negated()
        if (isLess(paths.exactLimit.compareTo(negated), paths.limitEps, -reducedEps)) {
            paths.exactLimit = negated
            paths.limitEps = -reducedEps
        }
        return true
    }

    override fun restoreLimitValueFrom(paths: DifferencePathScratch) {
        limit = paths.exactLimit
    }

    override fun matchesDisequalityBound(from: Int, to: Int, index: Int): Boolean =
        potentialEps[to] == potentialEps[from] && difference(to, from) == exactDiseqBound(index)

    @Suppress("LongParameterList")
    override fun advanceConsistentSccDisequalities(
        scc: Int,
        sccEnd: Int,
        nodePos: Int,
        diseq: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        sccNodes: IntArray,
        activeDiseqBySourceHead: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Long {
        val budget = stop.unmeteredSteps()
        if (budget <= 0 || nodePos >= sccEnd) return packSccCursor(nodePos, diseq)
        val eps = this.potentialEps
        var pos = nodePos
        var d = diseq
        var remaining = budget
        while (pos < sccEnd && remaining > 0) {
            val source = sccNodes[pos]
            if (d < 0) {
                val head = activeDiseqBySourceHead[source]
                if (head < 0) {
                    pos++
                    remaining--
                    continue
                }
                d = head
            }
            val sourceEps = eps[source]
            val sourcePotential = potential[source]
            while (d >= 0 && remaining > 0) {
                val target = diseqTarget[d]
                if (sccId[target] == scc &&
                    eps[target] == sourceEps &&
                    potential[target] - sourcePotential == exactDiseqBound(d)
                ) {
                    break
                }
                d = activeDiseqBySourceNext[d]
                remaining--
            }
            if (d >= 0) break
            pos++
        }
        if (budget != remaining) stop.consumeUnmeteredSteps(budget - remaining)
        return packSccCursor(pos, d)
    }

    @Suppress("LongParameterList")
    override fun advanceConsistentDisequalityChain(
        source: Int,
        scc: Int,
        start: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Int {
        val budget = stop.unmeteredSteps()
        if (budget <= 0 || start < 0) return start
        val eps = this.potentialEps
        val sourceEps = eps[source]
        val sourcePotential = potential[source]
        var d = start
        var remaining = budget
        while (d >= 0 && remaining > 0) {
            val target = diseqTarget[d]
            if (sccId[target] == scc &&
                eps[target] == sourceEps &&
                potential[target] - sourcePotential == exactDiseqBound(d)
            ) {
                break
            }
            d = activeDiseqBySourceNext[d]
            remaining--
        }
        if (budget != remaining) stop.consumeUnmeteredSteps(budget - remaining)
        return d
    }

    @Suppress("LongParameterList")
    override fun advanceConsistentActiveDisequalities(
        start: Int,
        end: Int,
        hasStrictEdge: Boolean,
        sccId: IntArray,
        activeDiseq: IntArrayList,
        diseqSource: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Int {
        val budget = stop.unmeteredSteps()
        if (budget <= 0 || start >= end) return start
        val limit = start + minOf(end - start, budget)
        val eps = this.potentialEps
        var pos = start
        while (pos < limit) {
            val d = activeDiseq[pos]
            val s = diseqSource[d]
            val t = diseqTarget[d]
            if (sccId[s] == sccId[t] && eps[t] == eps[s] && potential[t] - potential[s] == exactDiseqBound(d)) {
                break
            }
            pos++
        }
        if (pos > start) stop.consumeUnmeteredSteps(pos - start)
        return pos
    }

    override fun difference(node: Int, base: Int): BigFraction = potential[node] - potential[base]
    override fun work(a: BigFraction, b: BigFraction): Long = exactWorkUnits(a, b)
    override fun promoted(
        edgeCount: Int,
        strict: BooleanArray,
        exactEdgeBound: (Int) -> BigFraction,
        exactDiseqBound: (Int) -> BigFraction,
    ): DifferenceLane? = null

    override fun appendEdge(index: Int, bound: BigFraction, newStrict: BooleanArray, room: Long): Boolean {
        strict = newStrict
        if (index >= weights.size) {
            val nextSize = maxOf(index + 1, weights.size * 2)
            val prevWeights = weights
            weights = Array(nextSize) { if (it < prevWeights.size) prevWeights[it] else BigFraction.ZERO }
            reducedFrom = reducedFrom.copyOf(nextSize)
            reducedTo = reducedTo.copyOf(nextSize)
            val prevReduced = reducedWeights
            reducedWeights = Array(nextSize) { if (it < prevReduced.size) prevReduced[it] else BigFraction.ZERO }
        }
        weights[index] = bound
        reducedFrom[index] = null
        reducedTo[index] = null
        return true
    }

    override fun appendDisequality(index: Int, bound: BigFraction, room: Long): Boolean = true

    override fun clearValues() {
        sum = BigFraction.ZERO
        limit = BigFraction.ZERO
    }

    override fun reduceValue(edge: Int, from: Int, to: Int, accounting: WorkMeter?): Boolean {
        val weight = weights[edge]
        val source = potential[from]
        val target = potential[to]
        accounting?.charge(exactWorkUnits(source, weight) + exactWorkUnits(weight, target))
        if (reducedFrom[edge] !== source || reducedTo[edge] !== target) {
            reducedWeights[edge] = source + weight - target
            reducedFrom[edge] = source
            reducedTo[edge] = target
        }
        reduced = reducedWeights[edge]
        return true
    }

    override fun reducedSign(): Int = reduced.signum()

    override fun extendValue(paths: DifferencePathScratch, node: Int, accounting: WorkMeter?): Boolean {
        accounting?.charge(exactWorkUnits(paths.exactDistance[node], reduced))
        sum = paths.exactDistance[node] + reduced
        return true
    }

    override fun addWeightValue(edge: Int, accounting: WorkMeter?): Boolean {
        accounting?.charge(exactWorkUnits(sum, weights[edge]))
        sum += weights[edge]
        return true
    }

    override fun sumSign(): Int = sum.signum()
    override fun compareSumToLimit(): Int = sum.compareTo(limit)
    override fun compareSumToDistance(paths: DifferencePathScratch, node: Int): Int =
        sum.compareTo(paths.exactDistance[node])

    override fun storeSum(paths: DifferencePathScratch, node: Int) {
        paths.exactDistance[node] = sum
    }

    override fun shiftFits(node: Int, paths: DifferencePathScratch): Boolean = true

    override fun shiftValue(node: Int, paths: DifferencePathScratch, accounting: WorkMeter?) {
        accounting?.charge(exactWorkUnits(potential[node], paths.exactDistance[node]))
        potential[node] = potential[node] + paths.exactDistance[node] - limit
    }

    override fun recenterValues(): Boolean = true
}

private fun matchesScaledBound(sourcePotential: Long, targetPotential: Long, bound: Long): Boolean =
    sourcePotential + bound == targetPotential && !addOverflows(sourcePotential, bound)

internal fun packSccCursor(nodePos: Int, diseq: Int): Long =
    (nodePos.toLong() shl 32) or (diseq.toLong() and 0xFFFF_FFFFL)

internal fun unpackSccNodePos(packed: Long): Int = (packed ushr 32).toInt()

internal fun unpackSccDiseq(packed: Long): Int = packed.toInt()

internal fun exactWorkUnits(a: BigFraction, b: BigFraction): Long {
    val bits = a.maxBitLength().toLong() + b.maxBitLength().toLong()
    return 1L + bits / Long.SIZE_BITS
}

// Whether `a + b` leaves the range of `Long`. A wrapped `d = a - b` is caught by the same test on `b` and `d`.
internal fun addOverflows(a: Long, b: Long): Boolean {
    val sum = a + b
    return ((a xor sum) and (b xor sum)) < 0L
}

private fun isNegative(sign: Int, eps: Long): Boolean = sign < 0 || (sign == 0 && eps < 0L)

// Lexicographic order of two pairs from the order of their values and their eps parts.
internal fun isLess(order: Int, eps: Long, otherEps: Long): Boolean = order < 0 || (order == 0 && eps < otherEps)

private fun midpointOrNull(values: LongArray): Long? {
    var min = values[0]
    var max = values[0]
    for (value in values) {
        if (value < min) min = value
        if (value > max) max = value
    }
    val span = max - min
    return if (addOverflows(min, span)) null else min + (span ushr 1)
}
