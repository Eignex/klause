package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter

internal class CoverDominanceResult(
    val changed: Boolean,
    val interrupted: Boolean,
)

internal object CoverColumnDominance {
    private const val MAX_COLUMNS = 200_000
    private const val MAX_INDEX_WORK = 1_000_000L
    private const val MAX_COMPARE_WORK = 1_000_000L
    private const val COMPARE_WORK_PER_ENTRY = 16L

    private class Work(private val cancellation: ExecutionControl) : AutoCloseable {
        private val scan = ScanMeter(cancellation)
        private var remaining = MAX_INDEX_WORK
        private var comparisonCredit = 0L
        val stopped: Boolean get() = scan.stopped || remaining == 0L

        fun visit(): Boolean {
            if (remaining == 0L || !scan.visit(1L)) return false
            remaining--
            comparisonCredit++
            return true
        }

        fun admitCosts(costs: Map<Int, Long>): Boolean {
            val indexedPositive = costs.indexedPositiveBooleanWeight()
            if (indexedPositive != null) {
                if (!visit() || !indexedPositive) return false
                comparisonCredit += costs.size - 1L
                return true
            }
            for (cost in costs.values) {
                if (!visit()) return false
                if (cost > 0L) return true
            }
            return false
        }

        fun beginComparisons(): Boolean {
            remaining = minOf(MAX_COMPARE_WORK, comparisonCredit * COMPARE_WORK_PER_ENTRY)
            return scan.check()
        }

        override fun close() {
            scan.close()
            if (scan.stopped) cancellation()
        }
    }

    private class Column {
        var clauseCount = 0
        var signature = 0L
        var anchor = -1
        var anchorWidth = Int.MAX_VALUE
    }

    // Pins dominated positive-cost Boolean cover columns directly into matrix.columns using the shared
    // MatrixOccurrenceIndex with zero private BooleanPresolveReaders.
    fun pinOnMatrix(
        matrix: PresolveMatrix,
        costs: Map<Int, Long>,
        control: ExecutionControl = ExecutionControl.Never,
    ): CoverDominanceResult {
        if (costs.isEmpty() || matrix.numBoolVars > MAX_COLUMNS || control()) {
            return CoverDominanceResult(changed = false, interrupted = control())
        }
        return Work(control).use { work -> pinOnMatrixWithin(matrix, costs, work) }
    }

    private fun pinOnMatrixWithin(
        matrix: PresolveMatrix,
        costs: Map<Int, Long>,
        work: Work,
    ): CoverDominanceResult {
        if (!work.admitCosts(costs)) {
            return CoverDominanceResult(changed = false, interrupted = work.stopped)
        }
        val numBools = matrix.numBoolVars
        val columns = matrix.columns
        val eligible = BooleanArray(numBools) { true }
        val colMeta = arrayOfNulls<Column>(numBools)
        for (v in 0 until numBools) {
            if (!work.visit()) return CoverDominanceResult(changed = false, interrupted = true)
            if (columns.isBoolPinned(v)) eligible[v] = false
        }

        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return CoverDominanceResult(changed = false, interrupted = true)
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                // Any MatrixRow (Cardinality, PseudoBoolean, ReifiedLinear, etc.) excludes its Boolean columns.
                for (k in 0 until row.size) {
                    val ref = row.refs[k]
                    if (com.eignex.klause.ir.Term.isBool(ref)) {
                        if (!work.visit()) return CoverDominanceResult(changed = false, interrupted = true)
                        eligible[Lit.variable(com.eignex.klause.ir.Term.lit(ref))] = false
                    }
                }
                if (!row.isUnconditional) {
                    if (!work.visit()) return CoverDominanceResult(changed = false, interrupted = true)
                    eligible[row.activator] = false
                }
                continue
            }
            val factor = matrix.factorOrNull(slot) ?: continue
            val clause = factor as? Clause
            var cover = clause != null && clause.literals.size > 1
            if (clause != null) {
                for (lit in clause.literals) {
                    if (!work.visit()) return CoverDominanceResult(changed = false, interrupted = true)
                    if (!Lit.isPositive(lit) || Lit.variable(lit) >= numBools) cover = false
                }
            }
            for (v in factor.boolVars) {
                if (!work.visit()) return CoverDominanceResult(changed = false, interrupted = true)
                if (cover) {
                    val width = checkNotNull(clause).literals.size
                    val col = colMeta[v] ?: Column().also { colMeta[v] = it }
                    col.clauseCount++
                    col.signature = col.signature or (1L shl (slot and 63))
                    if (width < col.anchorWidth) {
                        col.anchor = slot
                        col.anchorWidth = width
                    }
                } else {
                    eligible[v] = false
                }
            }
        }
        if (!work.beginComparisons()) return CoverDominanceResult(changed = false, interrupted = true)

        val slotStamp = IntArray(matrix.slotCount)
        var stampGen = 0
        var changed = false
        for (x in 0 until numBools) {
            if (!work.visit()) return CoverDominanceResult(changed = changed, interrupted = true)
            val column = colMeta[x] ?: continue
            val cost = costs[x] ?: 0L
            if (!eligible[x] || cost <= 0L) continue
            val anchor = matrix.factorOrNull(column.anchor) as? Clause ?: continue
            val xSlots = matrix.liveBoolSlots(x, ExecutionControl.Never)
            for (lit in anchor.literals) {
                if (!work.visit()) return CoverDominanceResult(changed = changed, interrupted = true)
                val y = Lit.variable(lit)
                val otherCost = costs[y] ?: 0L
                if (!eligible[y] || otherCost < 0L || cost <= otherCost) continue
                val other = colMeta[y] ?: continue
                if (column.clauseCount > other.clauseCount ||
                    (column.signature and other.signature) != column.signature
                ) {
                    continue
                }
                val ySlots = matrix.liveBoolSlots(y, ExecutionControl.Never)
                stampGen++
                if (stampGen == Int.MAX_VALUE) {
                    slotStamp.fill(0)
                    stampGen = 1
                }
                val contained = containsAllSlots(ySlots, xSlots, slotStamp, stampGen, work)
                when (contained) {
                    null -> return CoverDominanceResult(changed = changed, interrupted = true)
                    false -> continue
                    true -> {
                        if (matrix.pinBool(x, false, ExecutionControl.Never)) changed = true
                        break
                    }
                }
            }
        }
        return CoverDominanceResult(changed = changed, interrupted = false)
    }

    private fun containsAllSlots(
        superset: IntArray,
        subset: IntArray,
        stamp: IntArray,
        gen: Int,
        work: Work,
    ): Boolean? {
        for (slot in superset) {
            if (!work.visit()) return null
            stamp[slot] = gen
        }
        for (slot in subset) {
            if (!work.visit()) return null
            if (stamp[slot] != gen) return false
        }
        return true
    }

    // Standalone entry point delegating to PresolveMatrix.
    @Suppress("UnusedParameter")
    fun pins(
        problem: Problem,
        costs: Map<Int, Long>,
        cancellation: ExecutionControl,
        occurrenceIndex: (() -> PresolveOccurrenceIndex?)? = null,
    ): List<Factor> {
        if (costs.isEmpty() || problem.numBoolVars > MAX_COLUMNS || cancellation()) return emptyList()
        val matrix = if (problem is BakedProblem) {
            PresolveMatrixCodec.loadFinite(problem, control = ExecutionControl.Never, foldSingleVar = false)
        } else {
            PresolveMatrixCodec.load(problem, control = ExecutionControl.Never, foldSingleVar = false)
        } ?: return emptyList()
        val res = pinOnMatrix(matrix, costs, cancellation)
        if (!res.changed) return emptyList()
        val pins = ArrayList<Factor>()
        for (b in 0 until matrix.numBoolVars) {
            if (matrix.columns.isNewlyPinnedBool(b)) {
                pins.add(Clause(intArrayOf(Lit.make(b, false))))
            }
        }
        return pins
    }
}
