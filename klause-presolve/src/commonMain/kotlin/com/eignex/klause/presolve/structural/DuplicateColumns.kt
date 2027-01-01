package com.eignex.klause.presolve.structural

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.DEFAULT_PASS_WORK_WEIGHT
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.linear.isAffineFoldableRow
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.addExactOrNull

internal object DuplicateColumns {

    private const val OPEN_PATTERNS = 4
    private const val SPLIT_BOUND_LIMIT = 1L shl 61

    private class Interrupted : RuntimeException()

    private fun visit(scan: ScanMeter, workWeight: Long) {
        if (!scan.visit(workWeight)) throw Interrupted()
    }

    // Unified duplicate-column merging directly on PresolveMatrix, using the shared occurrence index
    // and dirty cursors with zero pass-private occurrence construction.
    fun mergeOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveIntVars: Set<Int>,
        isFinite: Boolean,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        if (matrix.idleSince(cursor, empty = matrix.infeasible || matrix.numIntVars < 2, ints = true)) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        val scan = ScanMeter(control)
        val workWeight = DEFAULT_PASS_WORK_WEIGHT
        return try {
            val res = if (isFinite) {
                mergeFiniteOnMatrix(matrix, objectiveIntVars, scan, workWeight, control)
            } else {
                mergeSourceOnMatrix(matrix, objectiveIntVars, scan, workWeight, control)
            }
            if (!res.interrupted) matrix.syncCursor(cursor)
            res
        } catch (_: Interrupted) {
            MatrixPassResult.INTERRUPTED
        } finally {
            scan.flush()
            if (scan.stopped) control()
        }
    }

    // The columns one pass merges, with the steps that split each aggregate back into its two originals.
    private class MergePlan(val keepOf: IntArray) {
        val drops = IntArrayList()
        val steps = ArrayList<RebuildStep>()

        fun add(rep: Int, drop: Int, dropValue: RebuildStep) {
            keepOf[drop] = rep
            drops.add(drop)
            steps.add(dropValue)
            steps.add(RebuildStep.AffineValue(rep, 0L, intArrayOf(rep, drop), longArrayOf(1L, -1L), 1L))
        }
    }

    private fun mergeFiniteOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int>,
        scan: ScanMeter,
        workWeight: Long,
        control: ExecutionControl,
    ): MatrixPassResult {
        if (!scan.check()) return MatrixPassResult.INTERRUPTED
        val columns = matrix.columns
        val classes = duplicateClassesOnMatrix(matrix, objectiveIntVars, isFinite = true, scan, workWeight, control)
        val plan = MergePlan(identity(matrix.numIntVars, scan, workWeight))
        val reps = IntArrayList()
        val lowers = LongArrayList()
        val uppers = LongArrayList()
        for (members in classes.values) {
            visit(scan, workWeight)
            if (members.size < 2) continue
            val rep = members[0]
            var lower = columns.intLower(rep)
            var upper = columns.intUpper(rep)
            val folded = IntArrayList()
            val foldedAt = LongArrayList()
            for (k in 1 until members.size) {
                visit(scan, workWeight)
                val y = members[k]
                val lo = addExactOrNull(lower, columns.intLower(y)) ?: continue
                val hi = addExactOrNull(upper, columns.intUpper(y)) ?: continue
                folded.add(y)
                foldedAt.add(lower)
                lower = lo
                upper = hi
            }
            if (folded.size == 0) continue
            // Each merge widened the range the next one started from, so the splits undo in reverse order.
            for (k in folded.size - 1 downTo 0) {
                visit(scan, workWeight)
                val y = folded[k]
                plan.add(rep, y, remainderStep(y, rep, foldedAt[k], columns.intUpper(y)))
            }
            reps.add(rep)
            lowers.add(lower)
            uppers.add(upper)
        }
        return commit(matrix, plan, scan, workWeight, control) {
            for (i in 0 until reps.size) {
                visit(scan, workWeight)
                matrix.widenIntColumn(reps[i], lowers[i], uppers[i], control)
            }
        }
    }

    private fun mergeSourceOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int>,
        scan: ScanMeter,
        workWeight: Long,
        control: ExecutionControl,
    ): MatrixPassResult {
        if (!scan.check()) return MatrixPassResult.INTERRUPTED
        val columns = matrix.columns
        val classes = duplicateClassesOnMatrix(matrix, objectiveIntVars, isFinite = false, scan, workWeight, control)
        val plan = MergePlan(identity(matrix.numIntVars, scan, workWeight))
        for (members in classes.values) {
            visit(scan, workWeight)
            if (members.size < 2) continue
            val rep = sourceRepresentative(members, columns, scan, workWeight) ?: continue
            val folded = IntArrayList()
            for (k in 0 until members.size) {
                visit(scan, workWeight)
                val y = members[k]
                if (y != rep && absorbs(rep, y, columns)) folded.add(y)
            }
            for (k in folded.size - 1 downTo 0) {
                visit(scan, workWeight)
                plan.add(rep, folded[k], splitStep(rep, folded[k], columns))
            }
        }
        return commit(matrix, plan, scan, workWeight, control) {}
    }

    private fun identity(size: Int, scan: ScanMeter, workWeight: Long) = IntArray(size) {
        visit(scan, workWeight)
        it
    }

    // Widens the representatives, drops the merged terms and records the splits in one matrix transaction.
    @Suppress("LongParameterList")
    private inline fun commit(
        matrix: PresolveMatrix,
        plan: MergePlan,
        scan: ScanMeter,
        workWeight: Long,
        control: ExecutionControl,
        crossinline widen: () -> Unit,
    ): MatrixPassResult {
        if (plan.steps.isEmpty()) return MatrixPassResult.UNCHANGED
        val committed = matrix.runTransaction(control) {
            widen()
            rewriteMergedRows(matrix, plan.keepOf, plan.drops, scan, workWeight, control)
            matrix.pushRebuild(SourceRebuilds(plan.steps))
            if (!scan.check()) throw Interrupted()
            true
        }
        return if (committed == true) MatrixPassResult(changed = true) else MatrixPassResult.INTERRUPTED
    }

    @Suppress("LongParameterList")
    private fun rewriteMergedRows(
        matrix: PresolveMatrix,
        keepOf: IntArray,
        mergedDrops: IntArrayList,
        scan: ScanMeter,
        workWeight: Long,
        control: ExecutionControl,
    ) {
        val touchedSlots = IntHashSet()
        for (k in 0 until mergedDrops.size) {
            visit(scan, workWeight)
            val drop = mergedDrops[k]
            val slots = matrix.liveIntSlots(drop, ExecutionControl.Never)
            for (slot in slots) {
                visit(scan, workWeight)
                touchedSlots.add(slot)
            }
        }
        touchedSlots.forEach { slot ->
            visit(scan, workWeight)
            val row = matrix.readRow(slot, ExecutionControl.Never) as? MatrixRow.LongRow ?: return@forEach
            PresolveMatrix.recordRowVisit(control, 1L)
            val keptRefs = IntArrayList(row.size)
            val keptCoeffs = LongArrayList(row.size)
            for (i in 0 until row.size) {
                visit(scan, workWeight)
                val v = Term.intVar(row.refs[i])
                if (keepOf[v] != v) continue
                keptRefs.add(row.refs[i])
                keptCoeffs.add(row.coeffs[i])
            }
            val nextRow = MatrixRow.ofLong(
                refs = keptRefs.toIntArray(),
                coeffs = keptCoeffs.toLongArray(),
                hasLower = row.hasLower,
                lower = row.lower,
                hasUpper = row.hasUpper,
                upper = row.upper,
                excluded = row.excluded,
            )
            matrix.replaceRow(slot, nextRow, foldSingleVar = false, control = ExecutionControl.Never)
        }
    }

    @Suppress("LongParameterList")
    private fun duplicateClassesOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int>,
        isFinite: Boolean,
        scan: ScanMeter,
        workWeight: Long,
        control: ExecutionControl,
    ): Map<ColumnSignature, IntArrayList> {
        val columns = matrix.columns
        val occ = matrix.occurrences
        val classes = LinkedHashMap<ColumnSignature, IntArrayList>()
        for (v in 0 until matrix.numIntVars) {
            visit(scan, workWeight)
            if (v in objectiveIntVars || columns.intDomainOrNull(v) != null) continue
            if (!isFinite && !splitBoundsFit(columns, v)) continue
            if (isFinite && !columns.isIntClosed(v)) continue
            val deg = occ.intDegree(v)
            if (deg == 0) continue
            val slots = matrix.liveIntSlots(v, ExecutionControl.Never)
            if (slots.isEmpty()) continue
            slots.sort()
            val coeffs = LongArray(slots.size)
            var eligible = true
            for (k in slots.indices) {
                visit(scan, workWeight)
                val row = matrix.rowOrNull(slots[k])
                if (!isAffineFoldableRow(row, columns)) {
                    eligible = false
                    break
                }
                PresolveMatrix.recordRowVisit(control, 1L)
                val longRow = row as MatrixRow.LongRow
                val idx = longRow.indexOfRef(Term.ofIntVar(v))
                if (idx < 0) {
                    eligible = false
                    break
                }
                coeffs[k] = longRow.coeffs[idx]
            }
            if (!eligible) continue
            val sig = ColumnSignature(slots, coeffs)
            classes.getOrPut(sig) { IntArrayList() }.add(v)
        }
        return classes
    }

    private fun sourceRepresentative(
        members: IntArrayList,
        columns: MatrixColumns,
        scan: ScanMeter,
        workWeight: Long,
    ): Int? {
        var best: Int? = null
        var bestCount = 0
        val tried = BooleanArray(OPEN_PATTERNS)
        for (k in 0 until members.size) {
            visit(scan, workWeight)
            val r = members[k]
            val pattern = (if (columns.hasIntLower(r)) 0 else 1) + (if (columns.hasIntUpper(r)) 0 else 2)
            if (tried[pattern]) continue
            tried[pattern] = true
            var count = 0
            for (j in 0 until members.size) {
                visit(scan, workWeight)
                if (members[j] != r && absorbs(r, members[j], columns)) count++
            }
            if (count > bestCount) {
                best = r
                bestCount = count
            }
        }
        return best
    }

    private fun absorbs(rep: Int, y: Int, columns: MatrixColumns): Boolean =
        (!columns.hasIntLower(rep) || (columns.hasIntLower(y) && columns.intLower(y) == 0L)) &&
            (!columns.hasIntUpper(rep) || (columns.hasIntUpper(y) && columns.intUpper(y) == 0L))

    private fun splitStep(rep: Int, y: Int, columns: MatrixColumns): RebuildStep = when {
        columns.hasIntLower(rep) ->
            remainderStep(y, rep, columns.intLower(rep), if (columns.hasIntUpper(y)) columns.intUpper(y) else null)
        columns.hasIntUpper(y) -> RebuildStep.AffineValue(y, columns.intUpper(y), IntArray(0), LongArray(0), 1L)
        else -> {
            val atLower = if (columns.hasIntLower(y)) columns.intLower(y) else 0L
            RebuildStep.AffineValue(y, atLower, IntArray(0), LongArray(0), 1L)
        }
    }

    // `y` takes what the representative at its lower end leaves of the aggregate, up to its own upper end. The offset
    // is stated negated because the negative of a lower end can exceed Long.
    private fun remainderStep(y: Int, rep: Int, repLower: Long, yUpper: Long?): RebuildStep = RebuildStep.QuotientValue(
        y, repLower, intArrayOf(rep), longArrayOf(-1L), divisor = -1L, roundDown = true, clamp = yUpper,
    )

    private fun fitsSplit(bound: Long): Boolean = bound > -SPLIT_BOUND_LIMIT && bound < SPLIT_BOUND_LIMIT

    private fun splitBoundsFit(columns: MatrixColumns, v: Int): Boolean =
        (!columns.hasIntLower(v) || fitsSplit(columns.intLower(v))) &&
            (!columns.hasIntUpper(v) || fitsSplit(columns.intUpper(v))) &&
            (!columns.isIntClosed(v) || columns.intLower(v) <= columns.intUpper(v))

    private class ColumnSignature(private val rows: IntArray, private val coefficients: LongArray) {
        override fun hashCode(): Int = 31 * rows.contentHashCode() + coefficients.contentHashCode()

        override fun equals(other: Any?): Boolean = other is ColumnSignature &&
            rows.contentEquals(other.rows) && coefficients.contentEquals(other.coefficients)
    }
}
