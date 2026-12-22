package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.collections.MutableIntIntMap
import kotlin.math.abs

// The equations over real columns that hold at the walk's discrete assignment, solved for some of the columns in terms
// of the rest: a free column moves only with the determined columns its moves drag along. The equations are the linear
// rows that fix their sum and the factors that compute a real, taken at their slope. Columns an equation connects form
// a block, which is solved when first asked for and again once a row's activator or a slope changes.
//
// Rows behind RealLinearDefinitions stay out: applying a move recomputes the column they define, which no other
// factor reads.
internal class RealEquations(private val state: LocalSearchState, support: IntArray) {
    private val problem = state.problem
    private val count = problem.numRealVars
    private val supported = BooleanArray(count).also { for (r in support) it[r] = true }
    private val computed = Array(problem.numFactors) {
        state.checkScoringWork()
        ComputedReal.of(problem.factors[it])
    }

    // Columns a computed real reads. Solving a linear row for one would leave a product of two unheld columns.
    private val read = BooleanArray(count).also { for (c in computed) c?.operands?.forEach { r -> it[r] = true } }

    private val blockOf = arrayOfNulls<Block>(count)

    // Position in its block of the equation solved for a column, or -1 while the column is free.
    private val solvedBy = IntArray(count) { -1 }

    // Whether the free support columns alone fix a determined column.
    private val follows = BooleanArray(count)

    // Blocks that a discrete change or a slope can outdate.
    private val volatileBlocks = ArrayList<Block>()
    private var revision = -1L

    fun isSupported(real: Int): Boolean = supported[real]

    fun computedBy(factorId: Int): ComputedReal? = computed[factorId]

    // The linear row of a factor over reals, or null when it is another relation or defines a column by itself.
    fun rowOf(factorId: Int): FloatLinearInvariant? {
        if (problem.factors[factorId] !is Linear) return null
        if (state.realDefinitions?.isDefiningFactor(factorId) == true) return null
        return state.factors[factorId] as? FloatLinearInvariant
    }

    fun isFree(real: Int): Boolean {
        block(real)
        return solvedBy[real] < 0
    }

    // Whether a completion keeps the column's value: a support column does unless the others that are kept fix it, and
    // then holding it too would ask binary64 values to satisfy an equation exactly.
    fun isHeld(real: Int): Boolean = supported[real] && (isFree(real) || !follows[real])

    // Adds to out the move that shifts the free column by scale along with the columns it determines.
    fun addShift(out: SparseReals, free: Int, scale: Double) {
        out.add(free, scale)
        block(free).forEachDetermined(free) { real, slope -> out.add(real, scale * slope) }
    }

    // The free columns that move the column, each with the column's slope in it. A free column moves itself.
    inline fun forEachFree(real: Int, action: (free: Int, slope: Double) -> Unit) {
        val block = block(real)
        val position = solvedBy[real]
        if (position < 0) action(real, 1.0)
        else block.solved[position].forEach { key, weight -> if (key < count && key != real) action(key, -weight) }
    }

    // Moves the determined columns of point onto the equations its shift left by a remainder: curvature of the computed
    // reals, then rounding. The caller still checks the point, since a curve can fail to meet its equations nearby.
    fun settle(point: SparseReals): Boolean {
        val reader = RealReader { if (it in point) point[it] else state.assignment.realValue(it) }
        val touched = touchedBlocks
        touched.clear()
        for (i in 0 until point.size) blockOf[point.columnAt(i)]?.let { if (it !in touched) touched.add(it) }
        for (block in touched) if (!block.follow(point, reader)) return false
        var index = 0
        while (index < point.size) {
            val real = point.columnAt(index++)
            val position = solvedBy[real]
            if (position >= 0) blockOf[real]?.solveRow(position, real, point)
        }
        for (block in touched) block.compute(point, reader)
        return true
    }

    private val touchedBlocks = ArrayList<Block>()

    fun block(real: Int): Block {
        if (revision != state.assignmentRevision) dropOutdated()
        return blockOf[real] ?: Block(real).also { built ->
            for (r in built.reals) blockOf[r] = built
            if (built.isVolatile) volatileBlocks.add(built)
        }
    }

    // An interruption leaves the revision behind, so the next read checks the blocks this one did not reach.
    private fun dropOutdated() {
        var index = 0
        while (index < volatileBlocks.size) {
            val block = volatileBlocks[index]
            if (block.isCurrent()) {
                index++
                continue
            }
            for (r in block.reals) {
                blockOf[r] = null
                solvedBy[r] = -1
                follows[r] = false
            }
            volatileBlocks[index] = volatileBlocks.last()
            volatileBlocks.removeAt(volatileBlocks.size - 1)
        }
        revision = state.assignmentRevision
    }

    // Writes to the enclosing maps only once it is solved, so an interrupted solve leaves no trace.
    inner class Block(seed: Int) {
        val reals: IntArray

        // Factor ids: computed reals first, each after those it reads, then linear rows.
        private val equations: IntArray
        private val computedCount: Int
        private val slopes: DoubleArray

        // Rows whose activator decides whether they are equations.
        private val watched: IntArray
        private val watchedFixed: BooleanArray

        // Column solved for by each equation, or -1 for one the others imply. Row e reads
        // `column + sum(weight(k) * k) = 0` over free columns and the remainders of computed reals, where the remainder
        // of equation f has key count + f.
        private val pivots: IntArray
        val solved: Array<MutableIntDoubleMap>

        // The solved rows by key: entries starts(i) until starts(i + 1) belong to the key columnOf maps to i.
        private val columnOf = MutableIntIntMap()
        private val starts: IntArray
        private val targets: IntArray
        private val weights: DoubleArray

        val isVolatile: Boolean get() = watched.isNotEmpty() || computedCount > 0

        init {
            val members = IntArrayList()
            val memberSet = IntHashSet()
            val computedIds = IntArrayList()
            val rowIds = IntArrayList()
            val watchedIds = IntArrayList()
            val seen = IntHashSet()
            fun visit(real: Int) {
                if (memberSet.add(real)) members.add(real)
            }
            visit(seed)
            var next = 0
            while (next < members.size) {
                for (factorId in state.projection.realOccurrences[members[next++]]) {
                    if (!seen.add(factorId)) continue
                    state.checkScoringWork()
                    val function = computed[factorId]
                    if (function != null) {
                        computedIds.add(factorId)
                        visit(function.result)
                        function.operands.forEach(::visit)
                        continue
                    }
                    val row = rowOf(factorId) ?: continue
                    if (row.isConditional) watchedIds.add(factorId)
                    if (!row.fixesSum(state)) continue
                    rowIds.add(factorId)
                    row.realColumns.forEach(::visit)
                }
            }
            reals = members.toIntArray()
            computedCount = computedIds.size
            equations = operandsFirst(computedIds) + rowIds.toIntArray()
            watched = watchedIds.toIntArray()
            watchedFixed = BooleanArray(watched.size) { rowOf(watched[it])?.fixesSum(state) == true }
            slopes = currentSlopes()
            pivots = IntArray(equations.size) { -1 }
            solved = Array(equations.size) { MutableIntDoubleMap() }
            eliminate()

            var entries = 0
            for (row in solved) {
                row.forEach { key, _ ->
                    columnOf.addTo(key, 1)
                    entries++
                }
            }
            val keys = columnOf.keysToIntArray()
            starts = IntArray(keys.size + 1)
            for (i in keys.indices) {
                starts[i + 1] = starts[i] + columnOf.getOrDefault(keys[i], 0)
                columnOf.put(keys[i], i)
            }
            targets = IntArray(entries)
            weights = DoubleArray(entries)
            val filled = starts.copyOf()
            for (e in solved.indices) {
                solved[e].forEach { key, weight ->
                    val slot = filled[columnOf.getOrDefault(key, -1)]++
                    targets[slot] = pivots[e]
                    weights[slot] = weight
                }
            }
            for (e in pivots.indices) if (pivots[e] >= 0) solvedBy[pivots[e]] = e
            for (e in pivots.indices) if (pivots[e] >= 0) follows[pivots[e]] = followsSupport(e)
        }

        fun isCurrent(): Boolean {
            for (i in watched.indices) {
                state.checkScoringWork()
                if ((rowOf(watched[i])?.fixesSum(state) == true) != watchedFixed[i]) return false
            }
            var at = 0
            for (e in 0 until computedCount) {
                val function = checkNotNull(computed[equations[e]])
                for (k in function.operands.indices) {
                    state.checkScoringWork()
                    if (function.slope(state, k).toRawBits() != slopes[at++].toRawBits()) return false
                }
            }
            return true
        }

        // The columns that move with a key, free column or remainder, each with its slope in it.
        inline fun forEachDetermined(key: Int, action: (real: Int, slope: Double) -> Unit) {
            val column = columnOf.getOrDefault(key, -1)
            if (column < 0) return
            for (i in starts[column] until starts[column + 1]) action(targets[i], -weights[i])
        }

        // Newton steps on the computed reals. False when one has no finite value at the point.
        fun follow(point: SparseReals, reader: RealReader): Boolean {
            repeat(NEWTON_ROUNDS) {
                var settled = true
                for (e in 0 until computedCount) {
                    val function = checkNotNull(computed[equations[e]])
                    if (function.result !in point && !function.readsAny(point)) continue
                    state.checkScoringWork()
                    val value = function.value(state, reader)
                    if (!value.isFinite()) return false
                    val remainder = value - reader.at(function.result)
                    if (abs(remainder) <= SETTLED * maxOf(1.0, abs(value))) continue
                    settled = false
                    forEachDetermined(count + e) { real, slope -> point[real] = reader.at(real) + slope * remainder }
                }
                if (settled) return true
            }
            return true
        }

        // Solves a linear row for its own column again, since each move rounds.
        fun solveRow(e: Int, real: Int, point: SparseReals) {
            if (e < computedCount) return
            val row = rowOf(equations[e]) ?: return
            var drift = row.excess(state, equations[e])
            var own = 0.0
            var largest = 0.0
            for (i in row.realColumns.indices) {
                val column = row.realColumns[i]
                val weight = row.realWeights[i]
                largest = maxOf(largest, abs(weight))
                if (column == real) own = weight
                else if (column in point) drift += weight * (point[column] - state.assignment.realValue(column))
            }
            val value = state.assignment.realValue(real) - drift / own
            if (abs(own) >= RESOLVE_WEIGHT * largest && value.isFinite()) point[real] = value
        }

        // Writes the computed reals themselves, because some relations compare them bit for bit.
        fun compute(point: SparseReals, reader: RealReader) {
            for (e in 0 until computedCount) {
                val function = checkNotNull(computed[equations[e]])
                if (pivots[e] != function.result || !function.readsAny(point)) continue
                point[function.result] = function.value(state, reader)
            }
        }

        private fun ComputedReal.readsAny(point: SparseReals): Boolean = operands.any { it in point }

        private fun operandsFirst(ids: IntArrayList): IntArray {
            val producer = MutableIntIntMap()
            for (i in 0 until ids.size) producer.put(checkNotNull(computed[ids[i]]).result, i)
            val ordered = IntArrayList()
            val stack = IntArrayList()
            val marks = ByteArray(ids.size)
            for (root in 0 until ids.size) {
                if (marks[root] == UNSEEN) stack.add(root)
                while (stack.size > 0) {
                    val top = stack.last()
                    if (marks[top] == UNSEEN) {
                        marks[top] = OPENED
                        for (operand in checkNotNull(computed[ids[top]]).operands) {
                            val source = producer.getOrDefault(operand, -1)
                            if (source >= 0 && marks[source] == UNSEEN) stack.add(source)
                        }
                        continue
                    }
                    stack.truncateTo(stack.size - 1)
                    if (marks[top] == OPENED) ordered.add(ids[top])
                    marks[top] = ORDERED
                }
            }
            return ordered.toIntArray()
        }

        private fun currentSlopes(): DoubleArray {
            var size = 0
            for (e in 0 until computedCount) size += checkNotNull(computed[equations[e]]).operands.size
            val slopes = DoubleArray(size)
            var at = 0
            for (e in 0 until computedCount) {
                val function = checkNotNull(computed[equations[e]])
                for (k in function.operands.indices) slopes[at++] = function.slope(state, k)
            }
            return slopes
        }

        private fun eliminate() {
            val position = MutableIntIntMap()
            var at = 0
            for (e in equations.indices) {
                val row = solved[e]
                val function = computed[equations[e]]
                if (function != null) {
                    row.addTo(function.result, 1.0)
                    for (operand in function.operands) slopes[at++].let { if (it.isFinite()) row.addTo(operand, -it) }
                    row.put(count + e, -1.0)
                } else {
                    val source = checkNotNull(rowOf(equations[e]))
                    for (i in source.realColumns.indices) row.addTo(source.realColumns[i], source.realWeights[i])
                }
                // An earlier row can bring in columns solved for between the two, never before it.
                while (true) {
                    var earliest = Int.MAX_VALUE
                    row.forEachKey { earliest = minOf(earliest, position.getOrDefault(it, Int.MAX_VALUE)) }
                    if (earliest == Int.MAX_VALUE) break
                    substitute(row, earliest)
                }
                val pivot = choosePivot(row, function?.result ?: -1)
                if (pivot < 0) {
                    row.clear()
                    continue
                }
                val scale = row.getOrDefault(pivot, 0.0)
                row.remove(pivot)
                for (key in row.keysToIntArray()) row.put(key, row.getOrDefault(key, 0.0) / scale)
                pivots[e] = pivot
                position.put(pivot, e)
            }
            for (e in equations.indices.reversed()) {
                for (key in solved[e].keysToIntArray()) {
                    val later = position.getOrDefault(key, -1)
                    if (later >= 0) substitute(solved[e], later)
                }
            }
        }

        // Replaces the column equation e is solved for by the rest of that equation.
        private fun substitute(row: MutableIntDoubleMap, e: Int) {
            val weight = row.getOrDefault(pivots[e], 0.0)
            row.remove(pivots[e])
            solved[e].forEach { key, value ->
                state.checkScoringWork()
                val change = -weight * value
                if (abs(row.addTo(key, change)) <= CANCELLED * abs(change)) row.remove(key)
            }
        }

        // The column to solve a row for: the computed real itself, else one the score does not read, which leaves the
        // ones it reads free. A light column is passed over because dividing by its weight spreads rounding.
        private fun choosePivot(row: MutableIntDoubleMap, result: Int): Int {
            var largest = 0.0
            row.forEach { key, weight -> if (key < count) largest = maxOf(largest, abs(weight)) }
            if (abs(row.getOrDefault(result, 0.0)) > RESULT_WEIGHT * largest) return result
            var best = -1
            var bestRank = Int.MAX_VALUE
            var bestWeight = 0.0
            row.forEach { key, weight ->
                if (key < count && weight != 0.0 && abs(weight) >= PIVOT_WEIGHT * largest) {
                    val rank = (if (read[key]) 2 else 0) + (if (supported[key]) 1 else 0)
                    val heavier = abs(weight) > bestWeight || (abs(weight) == bestWeight && key < best)
                    if (rank < bestRank || (rank == bestRank && heavier)) {
                        best = key
                        bestRank = rank
                        bestWeight = abs(weight)
                    }
                }
            }
            return best
        }

        private fun followsSupport(e: Int): Boolean {
            var all = true
            fun kept(real: Int): Boolean = if (solvedBy[real] >= 0) follows[real] else supported[real]
            solved[e].forEach { key, _ ->
                if (key < count) {
                    all = all && supported[key]
                } else {
                    val function = checkNotNull(computed[equations[key - count]])
                    all = all && function.operands.all(::kept)
                }
            }
            return all
        }
    }

    private companion object {
        const val UNSEEN: Byte = 0
        const val OPENED: Byte = 1
        const val ORDERED: Byte = 2
        const val NEWTON_ROUNDS = 12

        // Relative remainder at which a computed real counts as met.
        const val SETTLED = 1e-14

        // Relative size below which a difference of two weights is rounding.
        const val CANCELLED = 1e-12
        const val PIVOT_WEIGHT = 1e-2
        const val RESULT_WEIGHT = 1e-6
        const val RESOLVE_WEIGHT = 1e-3
    }
}
