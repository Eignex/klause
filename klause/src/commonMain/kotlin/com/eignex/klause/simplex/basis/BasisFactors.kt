package com.eignex.klause.simplex.basis

import com.eignex.klause.util.SparseSlices
import com.eignex.koblas.SparseMatrix
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntDoubleMap
import kotlin.math.abs

internal data class LuPivotPolicy(
    val absoluteTolerance: Double = 1e-10,
    val relativeThreshold: Double = 0.1,
    val searchLimit: Int = 8,
    val maxEntries: Long = Long.MAX_VALUE,
    val maxWork: Long = Long.MAX_VALUE,
    val cancelled: () -> Boolean = { false },
) {
    init {
        require(absoluteTolerance.isFinite() && absoluteTolerance >= 0.0)
        require(relativeThreshold.isFinite() && relativeThreshold > 0.0 && relativeThreshold <= 1.0)
        require(searchLimit > 0)
        require(maxEntries >= 0L && maxWork >= 0L)
    }
}

internal data class LuBuildWork(
    val inputEntries: Int,
    val pivots: Int,
    val singletonPivots: Int,
    val kernelDimension: Int,
    val candidates: Long,
    val columnMaximumEntries: Long,
    val schurUpdates: Long,
    val fillCreated: Long,
    val factorEntries: Int,
    val denseEntryVisits: Long = 0,
)

internal data class LuBuildReport(
    val proposedOrder: Boolean,
    val reusedOrder: Boolean,
    val fallback: Boolean,
    val proposedRejection: LuBuildRejection?,
    val proposedWork: LuBuildWork?,
    val selectedWork: LuBuildWork,
    val dense: Boolean = false,
    val denseRejection: LuBuildRejection? = null,
    val denseRejectedWork: LuBuildWork? = null,
    val selectionUnits: Long = 0,
) {
    val units: Long = saturatedAdd(
        saturatedAdd(proposedWork?.units ?: 0, selectedWork.units),
        saturatedAdd(denseRejectedWork?.units ?: 0, selectionUnits),
    )
}

// These are floating-point declines, including exhausted numerical pivots, never exact rank claims.
internal enum class LuBuildRejection {
    NO_USABLE_PIVOT,
    NONFINITE_INPUT,
    ARITHMETIC_BREAKDOWN,
    STORAGE,
    WORK,
    CANCELLED
}

internal sealed interface LuBuildResult {
    val work: LuBuildWork
    val report: LuBuildReport

    class Built(val factors: LuFactors, override val work: LuBuildWork, override val report: LuBuildReport) :
        LuBuildResult

    class Rejected(val reason: LuBuildRejection, override val work: LuBuildWork, override val report: LuBuildReport) :
        LuBuildResult
}

// Published buffers and symbolic coordinates are immutable; mutable solve state belongs to each owner.
// L omits its unit diagonal; U includes its diagonal. Transposes provide row adjacency for reach.
internal class LuFactors(
    val basisColumns: IntArray,
    val basisUnitRows: IntArray,
    val symbolic: SymbolicLu,
    val lower: SparseMatrix,
    val upper: SparseMatrix,
    val lowerTranspose: SparseMatrix,
    val upperTranspose: SparseMatrix,
)

internal class BasisFactors private constructor(private val ownedSource: BasisSource) {
    constructor(matrix: SparseMatrix) : this(BasisSource(matrix))

    private val source = ownedSource.matrix
    val dimension: Int = source.rows
    private val buffers = LuBuffers(dimension)

    fun fork(): BasisFactors = BasisFactors(ownedSource)

    fun build(basisColumns: IntArray, policy: LuPivotPolicy = LuPivotPolicy()): LuBuildResult =
        build(basisColumns, IntArray(dimension) { -1 }, policy)

    fun build(
        basisColumns: IntArray,
        unitRows: IntArray,
        policy: LuPivotPolicy = LuPivotPolicy(),
        proposedOrder: SymbolicLu? = null,
    ): LuBuildResult {
        require(basisColumns.size == dimension)
        require(unitRows.size == dimension)
        for (slot in basisColumns.indices) {
            require(basisColumns[slot] == -1 || basisColumns[slot] in 0 until source.cols)
            require(unitRows[slot] == -1 || unitRows[slot] in 0 until dimension)
            require((basisColumns[slot] in 0 until source.cols) != (unitRows[slot] in 0 until dimension))
        }
        val columns = basisColumns.copyOf()
        val units = unitRows.copyOf()
        fun attempt(order: SymbolicLu?) = LuConstruction(source, columns, units, policy, order, buffers).build()

        val proposal = proposedOrder?.let { copyOrderProposal(it, dimension) }
        if (proposal != null) {
            val proposed = attempt(proposal)
            if (proposed is LuAttemptResult.Built) {
                return proposed.result(
                    LuBuildReport(true, true, false, null, null, proposed.work),
                )
            }
            val rejected = proposed as LuAttemptResult.Rejected
            val fallback = attempt(null)
            return fallback.result(
                LuBuildReport(
                    true,
                    false,
                    true,
                    rejected.reason,
                    rejected.work,
                    fallback.work,
                ),
            )
        }
        if (proposedOrder != null) {
            val fallback = attempt(null)
            return fallback.result(
                LuBuildReport(
                    true,
                    false,
                    true,
                    LuBuildRejection.NO_USABLE_PIVOT,
                    EMPTY_LU_BUILD_WORK,
                    fallback.work,
                ),
            )
        }
        val fresh = attempt(null)
        return fresh.result(LuBuildReport(false, false, false, null, null, fresh.work))
    }
}

private class LuBuffers(size: Int) {
    val stagedRows = IntArray(size)
    val stagedValues = DoubleArray(size)
    val candidatePositions = IntArray(size)
    val affectedRows = IntArray(size)
    val affectedColumns = IntArray(size)
    val multipliers = DoubleArray(size)
}

private val EMPTY_LU_BUILD_WORK = LuBuildWork(0, 0, 0, 0, 0, 0, 0, 0, 0)

internal fun copyOrderProposal(proposal: SymbolicLu, dimension: Int): SymbolicLu? {
    val rows = proposal.rowOrder.copyOf()
    val columns = proposal.columnOrder.copyOf()
    if (!rows.isPermutation(dimension) || !columns.isPermutation(dimension)) return null
    return SymbolicLu(rows, columns)
}

private fun IntArray.isPermutation(dimension: Int): Boolean {
    if (size != dimension) return false
    val seen = BooleanArray(dimension)
    for (value in this) {
        if (value !in 0 until dimension || seen[value]) return false
        seen[value] = true
    }
    return true
}

private sealed interface LuAttemptResult {
    val work: LuBuildWork

    class Built(val factors: LuFactors, override val work: LuBuildWork) : LuAttemptResult
    class Rejected(val reason: LuBuildRejection, override val work: LuBuildWork) : LuAttemptResult
}

private fun LuAttemptResult.result(report: LuBuildReport): LuBuildResult = when (this) {
    is LuAttemptResult.Built -> LuBuildResult.Built(factors, work, report)
    is LuAttemptResult.Rejected -> LuBuildResult.Rejected(reason, work, report)
}

private class LuConstruction(
    private val source: SparseMatrix,
    private val basisColumns: IntArray,
    private val unitRows: IntArray,
    private val policy: LuPivotPolicy,
    private val proposedOrder: SymbolicLu?,
    buffers: LuBuffers,
) {
    private val n = source.rows
    private val columns = arrayOfNulls<MutableIntDoubleMap>(n)
    private val singletonRows = IntArray(n) { -1 }
    private val singletonValues = DoubleArray(n)
    private val rows = Array(n) { IntHashSet() }
    private val rowBuckets = LuCountBuckets(n)
    private val columnBuckets = LuCountBuckets(n)
    private val columnMax = DoubleArray(n) { -1.0 }
    private val rowOrder = IntArray(n)
    private val columnOrder = IntArray(n)
    private val lower = LuEntries()
    private val upper = LuEntries()
    private val activeRows = BooleanArray(n) { true }
    private val stagedRows = buffers.stagedRows
    private val stagedValues = buffers.stagedValues
    private val candidatePositions = buffers.candidatePositions
    private val affectedRows = buffers.affectedRows
    private val affectedColumns = buffers.affectedColumns
    private val multipliers = buffers.multipliers
    private var inputEntries = 0
    private var pivots = 0
    private var singletonPivots = 0
    private var kernelDimension = 0
    private var candidates = 0L
    private var maximumEntries = 0L
    private var schurUpdates = 0L
    private var fillCreated = 0L

    private var reservedEntries = 0L
    private var storageStopped = false
    private var workStopped = false
    private var cancelled = false
    private val limited = policy.maxEntries != Long.MAX_VALUE || policy.maxWork != Long.MAX_VALUE

    private fun permitted(): Boolean {
        if (!limited) return true
        cancelled = cancelled || policy.cancelled()
        val units = inputEntries.toLong() + candidates + maximumEntries + schurUpdates +
            2L * (lower.size + upper.size)
        workStopped = workStopped || units >= policy.maxWork
        return !cancelled && !workStopped
    }

    private fun stopReason(fallback: LuBuildRejection): LuBuildRejection = when {
        cancelled -> LuBuildRejection.CANCELLED
        workStopped -> LuBuildRejection.WORK
        storageStopped -> LuBuildRejection.STORAGE
        else -> fallback
    }

    private fun reserveEntry(): Boolean {
        if (!limited) return true
        if (!permitted()) return false
        if (reservedEntries >= policy.maxEntries) {
            storageStopped = true
            return false
        }
        reservedEntries++
        return true
    }

    fun build(): LuAttemptResult {
        if (!load()) return rejected(stopReason(LuBuildRejection.NONFINITE_INPUT))
        var inKernel = false
        while (pivots < n) {
            if (!permitted()) return rejected(stopReason(LuBuildRejection.WORK))
            val proposed = proposedOrder?.let {
                LuPivot(it.rowOrder[pivots], it.columnOrder[pivots]).takeIf { pivot ->
                    acceptable(pivot.row, pivot.column)
                } ?: return rejected(stopReason(LuBuildRejection.NO_USABLE_PIVOT))
            }
            val singleton = if (proposed == null) singleton() else null
            if (proposed == null && singleton == null && !inKernel) {
                inKernel = true
                kernelDimension = n - pivots
            }
            val pivot = proposed ?: singleton ?: markowitz()
                ?: return rejected(stopReason(LuBuildRejection.NO_USABLE_PIVOT))
            if (!eliminate(pivot)) return rejected(stopReason(LuBuildRejection.ARITHMETIC_BREAKDOWN))
            if (singleton != null) singletonPivots++
            rowOrder[pivots] = pivot.row
            columnOrder[pivots] = pivot.column
            pivots++
        }
        val symbolic = SymbolicLu(rowOrder, columnOrder)
        val l = lower.matrix(n, symbolic.rowPosition, null)
        val u = upper.matrix(n, null, symbolic.columnPosition)
        val lt = lower.matrix(n, symbolic.rowPosition, null, transpose = true)
        val ut = upper.matrix(n, null, symbolic.columnPosition, transpose = true)
        return LuAttemptResult.Built(LuFactors(basisColumns, unitRows, symbolic, l, u, lt, ut), work())
    }

    private fun load(): Boolean {
        var finite = true
        for (j in 0 until n) {
            val unitRow = unitRows[j]
            if (unitRow >= 0) {
                inputEntries++
                if (!reserveEntry()) return false
                loadColumnEntry(unitRow, j, 1.0)
            } else {
                source.forEachInColumn(basisColumns[j]) { i, value ->
                    inputEntries++
                    if (!value.isFinite()) finite = false
                    if (value != 0.0 && reserveEntry()) loadColumnEntry(i, j, value)
                }
            }
            if (storageStopped || !permitted()) return false
        }
        for (i in n - 1 downTo 0) {
            rowBuckets.move(i, rows[i].size)
            columnBuckets.move(i, columnSize(i))
        }
        return finite
    }

    private fun loadColumnEntry(row: Int, column: Int, value: Double) {
        val entries = columns[column]
        val singletonRow = singletonRows[column]
        when {
            entries != null -> entries.put(row, value)
            singletonRow < 0 -> {
                singletonRows[column] = row
                singletonValues[column] = value
            }
            else -> {
                val expanded = MutableIntDoubleMap()
                expanded.put(singletonRow, singletonValues[column])
                expanded.put(row, value)
                columns[column] = expanded
                singletonRows[column] = -1
            }
        }
        rows[row].add(column)
    }

    private fun columnSize(column: Int): Int {
        val entries = columns[column]
        return if (entries != null) entries.size else if (singletonRows[column] < 0) 0 else 1
    }

    private fun columnValue(row: Int, column: Int): Double {
        val entries = columns[column]
        if (entries != null) return entries.getOrDefault(row, 0.0)
        return if (row >= 0 && singletonRows[column] == row) singletonValues[column] else 0.0
    }

    private inline fun visitColumn(column: Int, visit: (Int, Double) -> Unit) {
        val entries = columns[column]
        if (entries != null) {
            entries.forEach(visit)
        } else {
            val row = singletonRows[column]
            if (row >= 0) visit(row, singletonValues[column])
        }
    }

    private fun removeColumnEntry(row: Int, column: Int) {
        val entries = columns[column]
        if (entries != null) {
            entries.remove(row)
        } else if (singletonRows[column] == row) {
            singletonRows[column] = -1
        }
    }

    private fun singleton(): LuPivot? {
        var j = columnBuckets.first(1)
        while (j >= 0) {
            var row = -1
            visitColumn(j) { i, _ -> row = i }
            if (acceptable(row, j)) return LuPivot(row, j)
            j = columnBuckets.next(j)
        }
        var i = rowBuckets.first(1)
        while (i >= 0) {
            var column = -1
            rows[i].forEach { column = it }
            if (acceptable(i, column)) return LuPivot(i, column)
            i = rowBuckets.next(i)
        }
        return null
    }

    private fun acceptable(row: Int, column: Int): Boolean {
        candidates++
        val magnitude = abs(columnValue(row, column))
        if (!(magnitude > 0.0 && magnitude >= policy.absoluteTolerance)) return false
        if (columnSize(column) == 1) return true
        val cached = columnMax[column]
        if (cached >= 0.0) return magnitude >= policy.relativeThreshold * cached
        if (!permitted()) return false
        return magnitude >= policy.relativeThreshold * columnMaximum(column, stageColumn(column))
    }

    // Markowitz pivot selection with threshold pivoting: minimise (r - 1)(c - 1) over a bounded search of the
    // sparsest columns and rows. H. M. Markowitz, "The elimination form of the inverse and its application to
    // linear programming", Management Science 3(3), 1957, https://doi.org/10.1287/mnsc.3.3.255.
    private fun markowitz(): LuPivot? {
        var best: LuPivot? = null
        var bestMerit = Long.MAX_VALUE
        var bestMagnitude = 0.0
        var searched = 0
        fun considerAccepted(i: Int, j: Int) {
            val merit = (rows[i].size - 1).toLong() * (columnSize(j) - 1)
            val magnitude = abs(columnValue(i, j))
            val previous = best
            val better = when {
                merit != bestMerit -> merit < bestMerit
                magnitude != bestMagnitude -> magnitude > bestMagnitude
                previous == null -> true
                j != previous.column -> j < previous.column
                else -> i < previous.row
            }
            if (better) {
                best = LuPivot(i, j)
                bestMerit = merit
                bestMagnitude = magnitude
            }
        }
        fun consider(i: Int, j: Int) {
            if (acceptable(i, j)) considerAccepted(i, j)
        }
        for (count in 2..n) {
            var j = columnBuckets.first(count)
            while (j >= 0) {
                if (!permitted()) return null
                val entries = stageColumn(j)
                val eligible = SparseSlices.pivotCandidatePositions(
                    stagedRows, 0, stagedValues, 0, entries, activeRows,
                    columnMaximum(j, entries), policy.absoluteTolerance, policy.relativeThreshold,
                    candidatePositions, 0,
                )
                candidates = saturatedAdd(candidates, entries.toLong())
                for (k in 0 until eligible) considerAccepted(stagedRows[candidatePositions[k]], j)
                searched++
                if (best != null && searched >= policy.searchLimit) return best
                j = columnBuckets.next(j)
            }
            var i = rowBuckets.first(count)
            while (i >= 0) {
                rows[i].forEach { column -> consider(i, column) }
                searched++
                if (best != null && searched >= policy.searchLimit) return best
                i = rowBuckets.next(i)
            }
            // All smaller counts were inspected. Unvisited entries have merit at least count squared.
            if (best != null && bestMerit <= count.toLong() * count) return best
        }
        return best
    }

    // Each pass of [eliminate] is its own method: in one body, the per-column Schur loop and the collection loops
    // make C2 compile the whole elimination again on-stack for each loop it enters.
    private fun eliminate(pivot: LuPivot): Boolean {
        val i = pivot.row
        val j = pivot.column
        val diagonal = columnValue(i, j)
        val affectedRowCount = collectAffectedRows(i, j)
        val affectedColumnCount = collectAffectedColumns(i)
        if (!recordMultipliers(j, diagonal, affectedRowCount)) return false
        rowBuckets.remove(i)
        activeRows[i] = false
        columnBuckets.remove(j)
        for (position in 0 until affectedColumnCount) {
            val column = affectedColumns[position]
            val top = columnValue(i, column)
            if (!reserveEntry()) return false
            upper.add(pivots, column, top)
            removeColumnEntry(i, column)
            if (column == j) continue
            if (!schurUpdate(column, top, affectedRowCount)) return false
            columnBuckets.move(column, columnSize(column))
            // Singleton elimination can retire several entries before any pivot tests this column.
            columnMax[column] = -1.0
        }
        detachPivotColumn(j, affectedRowCount)
        columns[j] = null
        rows[i].clear()
        return true
    }

    private fun collectAffectedRows(i: Int, j: Int): Int {
        var count = 0
        visitColumn(j) { row, _ -> if (row != i) affectedRows[count++] = row }
        affectedRows.sort(0, count)
        return count
    }

    private fun collectAffectedColumns(i: Int): Int {
        var count = 0
        rows[i].forEach { column -> affectedColumns[count++] = column }
        affectedColumns.sort(0, count)
        return count
    }

    // Each affected row's multiplier into [multipliers] and the lower factor; false on a zero or nonfinite one.
    private fun recordMultipliers(j: Int, diagonal: Double, affectedRowCount: Int): Boolean {
        for (k in 0 until affectedRowCount) {
            val multiplier = columnValue(affectedRows[k], j) / diagonal
            if (!multiplier.isFinite() || multiplier == 0.0) return false
            multipliers[k] = multiplier
            if (!reserveEntry()) return false
            lower.add(affectedRows[k], pivots, multiplier)
        }
        return true
    }

    // Subtract the pivot row's [top] entry times each multiplier from [column]; false on a nonfinite update.
    private fun schurUpdate(column: Int, top: Double, affectedRowCount: Int): Boolean {
        // The pivot row was already removed. An original singleton has no other entry to copy into the core.
        var entries = columns[column]
        for (k in 0 until affectedRowCount) {
            if (!permitted()) return false
            val row = affectedRows[k]
            val product = multipliers[k] * top
            val before = if (entries == null) 0.0 else entries.getOrDefault(row, 0.0)
            val after = before - product
            schurUpdates++
            if (!product.isFinite() || product == 0.0 || !after.isFinite()) return false
            when {
                after == 0.0 -> {
                    entries?.remove(row)
                    rows[row].remove(column)
                }

                else -> {
                    if (before == 0.0 && !reserveEntry()) return false
                    if (entries == null) {
                        entries = MutableIntDoubleMap()
                        columns[column] = entries
                    }
                    entries.put(row, after)
                    if (before == 0.0) {
                        rows[row].add(column)
                        fillCreated++
                    }
                }
            }
        }
        return true
    }

    private fun detachPivotColumn(j: Int, affectedRowCount: Int) {
        for (position in 0 until affectedRowCount) {
            val row = affectedRows[position]
            rows[row].remove(j)
            rowBuckets.move(row, rows[row].size)
        }
    }

    private fun columnMaximum(column: Int, entries: Int): Double {
        val cached = columnMax[column]
        if (cached >= 0.0) return cached
        maximumEntries = saturatedAdd(maximumEntries, entries.toLong())
        val computed = SparseSlices.activeColumnMaxAbs(
            stagedRows,
            0,
            stagedValues,
            0,
            entries,
            activeRows,
        )
        columnMax[column] = computed
        return computed
    }

    private fun stageColumn(column: Int): Int {
        var count = 0
        visitColumn(column) { row, value ->
            stagedRows[count] = row
            stagedValues[count] = value
            count++
        }
        return count
    }

    private fun work() = LuBuildWork(
        inputEntries, pivots, singletonPivots, kernelDimension, candidates, maximumEntries,
        schurUpdates, fillCreated, lower.size + upper.size,
    )

    private fun rejected(reason: LuBuildRejection) = LuAttemptResult.Rejected(reason, work())
}

internal fun LuFactors.copyOwned(): LuFactors = LuFactors(
    basisColumns.copyOf(),
    basisUnitRows.copyOf(),
    SymbolicLu(symbolic.rowOrder.copyOf(), symbolic.columnOrder.copyOf()),
    lower.copyOwned(),
    upper.copyOwned(),
    lowerTranspose.copyOwned(),
    upperTranspose.copyOwned(),
)

private fun SparseMatrix.copyOwned(): SparseMatrix = SparseMatrix.wrap(
    rows,
    cols,
    copyColumnPointers(),
    copyRowIndices(),
    values.copyOf(),
)

private class LuPivot(val row: Int, val column: Int)

private class LuEntries {
    private val rows = IntArrayList()
    private val columns = IntArrayList()
    private var values = DoubleArray(8)
    val size: Int get() = rows.size

    fun add(row: Int, column: Int, value: Double) {
        if (size == values.size) values = values.copyOf(size * 2)
        values[size] = value
        rows.add(row)
        columns.add(column)
    }

    fun matrix(n: Int, rowMap: IntArray?, columnMap: IntArray?, transpose: Boolean = false): SparseMatrix {
        val row = IntArray(size) { rowMap?.get(rows[it]) ?: rows[it] }
        val column = IntArray(size) { columnMap?.get(columns[it]) ?: columns[it] }
        return SparseMatrix.ofTriplets(
            n,
            n,
            if (transpose) column else row,
            if (transpose) row else column,
            values.copyOf(size),
        )
    }
}
