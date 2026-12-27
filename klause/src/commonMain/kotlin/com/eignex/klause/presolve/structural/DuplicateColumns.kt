package com.eignex.klause.presolve.structural

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.DEFAULT_PASS_WORK_WEIGHT
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.toLongExact

internal class DuplicateColumnsResult(
    val changed: Boolean,
    val interrupted: Boolean,
    val finiteBatches: List<List<ColumnMerge>> = emptyList(),
)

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
    ): DuplicateColumnsResult {
        if (matrix.idleSince(cursor, empty = matrix.infeasible || matrix.numIntVars < 2, ints = true)) {
            return DuplicateColumnsResult(changed = false, interrupted = false)
        }
        if (control()) return DuplicateColumnsResult(changed = false, interrupted = true)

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
            DuplicateColumnsResult(changed = false, interrupted = true)
        } finally {
            scan.flush()
            if (scan.stopped) control()
        }
    }

    private fun mergeFiniteOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int>,
        scan: ScanMeter,
        workWeight: Long,
        control: ExecutionControl,
    ): DuplicateColumnsResult {
        if (!scan.check()) return DuplicateColumnsResult(changed = false, interrupted = true)
        val n = matrix.numIntVars
        val columns = matrix.columns
        val classes = duplicateClassesOnMatrix(matrix, objectiveIntVars, isFinite = true, scan, workWeight, control)
        var hasMulti = false
        for (members in classes.values) {
            visit(scan, workWeight)
            if (members.size >= 2) {
                hasMulti = true
                break
            }
        }
        if (!hasMulti) return DuplicateColumnsResult(changed = false, interrupted = false)

        val keepOf = IntArray(n) {
            visit(scan, workWeight)
            it
        }
        val runningLo = LongArray(n) {
            visit(scan, workWeight)
            if (columns.hasIntLower(it)) columns.intLower(it) else 0L
        }
        val runningHi = LongArray(n) {
            visit(scan, workWeight)
            if (columns.hasIntUpper(it)) columns.intUpper(it) else 0L
        }
        val batches = ArrayList<ArrayList<ColumnMerge>>()
        val mergedDrops = IntArrayList()
        val mergedReps = IntArrayList()
        for (members in classes.values) {
            visit(scan, workWeight)
            if (members.size < 2) continue
            val rep = members[0]
            var batchIndex = 0
            for (k in 1 until members.size) {
                visit(scan, workWeight)
                val drop = members[k]
                val lo = addExactOrNull(runningLo[rep], runningLo[drop]) ?: continue
                val hi = addExactOrNull(runningHi[rep], runningHi[drop]) ?: continue
                val keepDom = IntDomain(runningLo[rep], runningHi[rep])
                val dropDom = IntDomain(runningLo[drop], runningHi[drop])
                if (batchIndex == batches.size) batches.add(ArrayList())
                batches[batchIndex++].add(
                    ColumnMerge(keep = rep, drop = drop, keepDomain = keepDom, dropDomain = dropDom),
                )
                keepOf[drop] = rep
                mergedDrops.add(drop)
                runningLo[rep] = lo
                runningHi[rep] = hi
            }
            if (batchIndex > 0) mergedReps.add(rep)
        }
        if (batches.isEmpty()) return DuplicateColumnsResult(changed = false, interrupted = false)

        // Commit column domain widenings and row term drops atomically in a matrix transaction.
        val committed = matrix.runTransaction(control) {
            for (i in 0 until mergedReps.size) {
                visit(scan, workWeight)
                val rep = mergedReps[i]
                matrix.widenIntColumn(rep, runningLo[rep], runningHi[rep], control)
            }
            rewriteMergedRows(matrix, keepOf, mergedDrops, scan, workWeight, control)
            if (!scan.check()) throw Interrupted()
            true
        }
        if (committed != true) return DuplicateColumnsResult(changed = false, interrupted = true)
        return DuplicateColumnsResult(changed = true, interrupted = false, finiteBatches = batches)
    }

    private fun mergeSourceOnMatrix(
        matrix: PresolveMatrix,
        objectiveIntVars: Set<Int>,
        scan: ScanMeter,
        workWeight: Long,
        control: ExecutionControl,
    ): DuplicateColumnsResult {
        if (!scan.check()) return DuplicateColumnsResult(changed = false, interrupted = true)
        val n = matrix.numIntVars
        val columns = matrix.columns
        val classes = duplicateClassesOnMatrix(matrix, objectiveIntVars, isFinite = false, scan, workWeight, control)
        val keepOf = IntArray(n) {
            visit(scan, workWeight)
            it
        }
        val steps = ArrayList<RebuildStep>()
        val mergedDrops = IntArrayList()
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
                val y = folded[k]
                keepOf[y] = rep
                mergedDrops.add(y)
                steps.add(splitStep(rep, y, columns))
                steps.add(RebuildStep.AffineValue(rep, 0L, intArrayOf(rep, y), longArrayOf(1L, -1L), 1L))
            }
        }
        if (steps.isEmpty()) return DuplicateColumnsResult(changed = false, interrupted = false)

        val committed = matrix.runTransaction(control) {
            rewriteMergedRows(matrix, keepOf, mergedDrops, scan, workWeight, control)
            matrix.pushRebuild(SourceRebuilds(steps))
            if (!scan.check()) throw Interrupted()
            true
        }
        if (committed != true) return DuplicateColumnsResult(changed = false, interrupted = true)
        return DuplicateColumnsResult(changed = true, interrupted = false)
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
                if (!isAggregatableRow(row, columns)) {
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

    private fun isAggregatableRow(row: MatrixRow?, columns: MatrixColumns): Boolean {
        if (row !is MatrixRow.LongRow) return false
        return row.isUnconditional && row.isIntOnly &&
            !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE &&
            !columns.rowEquilibrationAdmitsIntegerSlack(row.coeffs)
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
        columns.hasIntLower(rep) -> RebuildStep.QuotientValue(
            y,
            -columns.intLower(rep),
            intArrayOf(rep),
            longArrayOf(1L),
            1L,
            roundDown = true,
            clamp = if (columns.hasIntUpper(y)) columns.intUpper(y) else null,
        )
        columns.hasIntUpper(y) -> RebuildStep.AffineValue(y, columns.intUpper(y), IntArray(0), LongArray(0), 1L)
        else -> {
            val atLower = if (columns.hasIntLower(y)) columns.intLower(y) else 0L
            RebuildStep.AffineValue(y, atLower, IntArray(0), LongArray(0), 1L)
        }
    }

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

internal class ColumnMerge(val keep: Int, val drop: Int, val keepDomain: IntDomain, val dropDomain: IntDomain)

private fun splitColumnMerge(ints: LongArray, m: ColumnMerge) {
    val z = bigIntOf(ints[m.keep])
    val lower = maxOf(bigIntOf(m.keepDomain.min), z - bigIntOf(m.dropDomain.max))
    val upper = minOf(bigIntOf(m.keepDomain.max), z - bigIntOf(m.dropDomain.min))
    check(lower <= upper) { "Aggregate has no feasible duplicate-column split" }
    val x = lower.toLongExact()
    val y = (z - lower).toLongExact()
    check(y in m.dropDomain.min..m.dropDomain.max) { "Duplicate-column split is outside its domain" }
    ints[m.keep] = x
    ints[m.drop] = y
}

// One batch of duplicate-column aggregations holding the data to split each aggregate back into its two originals.
internal class DuplicateColumnMerge(private val merges: List<ColumnMerge>) {
    fun reconstruct(sample: Sample): Sample {
        if (merges.isEmpty()) return sample
        val ints = sample.ints
        for (m in merges) splitColumnMerge(ints, m)
        return sample.copy(ints = ints)
    }
}

// Each batch builds on the previous batch's widened representative domain, so splits undo in reverse order.
internal class DuplicateColumnMerges(private val batches: List<List<ColumnMerge>>) {
    fun reconstruct(sample: Sample): Sample {
        if (batches.all { it.isEmpty() }) return sample
        val ints = sample.ints
        for (i in batches.lastIndex downTo 0) {
            for (m in batches[i]) splitColumnMerge(ints, m)
        }
        return sample.copy(ints = ints)
    }
}
