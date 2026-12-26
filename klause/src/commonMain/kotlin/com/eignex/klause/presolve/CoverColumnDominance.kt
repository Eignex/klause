package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.ScanMeter

internal class CoverDominanceResumeState {
    var nextBoolVar: Int = 0
    var slotLogAtStop: Int = -1
    var boolLogAtStop: Int = -1

    fun unchangedSinceStop(matrix: PresolveMatrix): Boolean =
        slotLogAtStop == matrix.changeLog.slotLogSize && boolLogAtStop == matrix.changeLog.boolColLogSize

    fun recordStop(matrix: PresolveMatrix, nextVar: Int) {
        nextBoolVar = if (matrix.numBoolVars > 0) nextVar.coerceIn(0, matrix.numBoolVars) else 0
        slotLogAtStop = matrix.changeLog.slotLogSize
        boolLogAtStop = matrix.changeLog.boolColLogSize
    }

    fun clear() {
        nextBoolVar = 0
        slotLogAtStop = -1
        boolLogAtStop = -1
    }
}

internal object CoverColumnDominance {
    private class Work(private val cancellation: ExecutionControl) : AutoCloseable {
        private val scan = ScanMeter(cancellation)
        val stopped: Boolean get() = scan.stopped

        fun visit(): Boolean = scan.visit(1L)

        fun admitCosts(costs: Map<Int, Long>): Boolean {
            val indexedPositive = costs.indexedPositiveBooleanWeight()
            if (indexedPositive != null) {
                return visit() && indexedPositive
            }
            for (cost in costs.values) {
                if (!visit()) return false
                if (cost > 0L) return true
            }
            return false
        }

        fun flush() = scan.flush()

        fun check(): Boolean = scan.check()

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
    // MatrixOccurrenceIndex with zero private reader tables.
    fun pinOnMatrix(
        matrix: PresolveMatrix,
        costs: Map<Int, Long>,
        control: ExecutionControl = ExecutionControl.Never,
        resume: CoverDominanceResumeState = CoverDominanceResumeState(),
    ): MatrixPassResult {
        if (costs.isEmpty() || matrix.numBoolVars == 0) {
            resume.clear()
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED
        return Work(control).use { work -> pinOnMatrixWithin(matrix, costs, work, control, resume) }
    }

    private fun pinOnMatrixWithin(
        matrix: PresolveMatrix,
        costs: Map<Int, Long>,
        work: Work,
        control: ExecutionControl,
        resume: CoverDominanceResumeState,
    ): MatrixPassResult {
        if (!work.admitCosts(costs)) {
            if (!work.stopped) resume.clear()
            return MatrixPassResult(changed = false, interrupted = work.stopped)
        }
        work.flush()
        val numBools = matrix.numBoolVars
        if (!control.fitsPresolveEntry(numBools.toLong() + matrix.slotCount)) return MatrixPassResult.INTERRUPTED
        val columns = matrix.columns
        val eligible = BooleanArray(numBools) { true }
        val colMeta = arrayOfNulls<Column>(numBools)
        for (v in 0 until numBools) {
            if (!work.visit()) return MatrixPassResult.INTERRUPTED
            if (columns.isBoolPinned(v)) eligible[v] = false
        }

        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return MatrixPassResult.INTERRUPTED
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                // Any MatrixRow (Cardinality, PseudoBoolean, reified Linear, etc.) excludes its Boolean columns.
                for (k in 0 until row.size) {
                    val ref = row.refs[k]
                    if (Term.isBool(ref)) {
                        if (!work.visit()) return MatrixPassResult.INTERRUPTED
                        eligible[Lit.variable(Term.lit(ref))] = false
                    }
                }
                if (!row.isUnconditional) {
                    if (!work.visit()) return MatrixPassResult.INTERRUPTED
                    eligible[row.activator] = false
                }
                continue
            }
            val factor = matrix.factorOrNull(slot) ?: continue
            val clause = factor as? Clause
            var cover = clause != null && clause.literals.size > 1
            if (clause != null) {
                for (lit in clause.literals) {
                    if (!work.visit()) return MatrixPassResult.INTERRUPTED
                    if (!Lit.isPositive(lit) || Lit.variable(lit) >= numBools) cover = false
                }
            }
            for (v in factor.boolVars) {
                if (!work.visit()) return MatrixPassResult.INTERRUPTED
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
        if (!work.check()) return MatrixPassResult.INTERRUPTED

        val startVar = resume.nextBoolVar.coerceIn(0, numBools)
        val wrap = startVar > 0 && !resume.unchangedSinceStop(matrix)
        val slotMarks = GenerationMarks(matrix.slotCount)
        var changed = false

        fun scanRange(from: Int, to: Int): Int {
            for (x in from until to) {
                if (!work.visit()) return x
                val column = colMeta[x] ?: continue
                val cost = costs[x] ?: 0L
                if (!eligible[x] || cost <= 0L) continue
                val anchor = matrix.factorOrNull(column.anchor) as? Clause ?: continue
                val xSlots = matrix.liveBoolSlots(x, ExecutionControl.Never)
                for (lit in anchor.literals) {
                    if (!work.visit()) return x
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
                    slotMarks.clear()
                    val contained = containsAllSlots(ySlots, xSlots, slotMarks, work)
                    when (contained) {
                        null -> return x
                        false -> continue
                        true -> {
                            if (matrix.pinBool(x, false, ExecutionControl.Never)) changed = true
                            break
                        }
                    }
                }
            }
            return to
        }

        val firstStop = scanRange(startVar, numBools)
        if (firstStop < numBools) {
            resume.recordStop(matrix, firstStop)
            return MatrixPassResult(changed = changed, interrupted = true)
        }
        if (wrap) {
            val wrapStop = scanRange(0, startVar)
            if (wrapStop < startVar) {
                resume.recordStop(matrix, wrapStop)
                return MatrixPassResult(changed = changed, interrupted = true)
            }
        }
        resume.clear()
        return MatrixPassResult(changed = changed)
    }

    private fun containsAllSlots(
        superset: IntArray,
        subset: IntArray,
        marks: GenerationMarks,
        work: Work,
    ): Boolean? {
        for (slot in superset) {
            if (!work.visit()) return null
            marks.add(slot)
        }
        for (slot in subset) {
            if (!work.visit()) return null
            if (slot !in marks) return false
        }
        return true
    }
}
