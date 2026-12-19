package com.eignex.klause.simplex.basis

import com.eignex.util.collections.IntArrayList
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
    val lower: SparseCscMatrix,
    val upper: SparseCscMatrix,
    val lowerTranspose: SparseCscMatrix,
    val upperTranspose: SparseCscMatrix,
)

internal class BasisFactors private constructor(private val ownedSource: BasisSource) {
    constructor(matrix: SparseCscMatrix) : this(BasisSource(matrix))

    private val source = ownedSource.matrix
    val dimension: Int = source.rows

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
        val unlimited = policy.maxEntries == Long.MAX_VALUE && policy.maxWork == Long.MAX_VALUE
        if (proposedOrder == null && unlimited) {
            buildDiagonal(columns, units, policy.absoluteTolerance)?.let { return it }
        }
        val buffers = LuBuffers(dimension)
        var incidence: PackedLuIncidence? = null
        fun attempt(order: SymbolicLu?): LuAttemptResult {
            val active = incidence ?: PackedLuIncidence(dimension, buffers.compactScratch)
            incidence = null
            val result = LuConstruction(source, columns, units, policy, order, active, buffers).build()
            if (order != null && result is LuAttemptResult.Rejected) {
                active.reset()
                incidence = active
            }
            return result
        }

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

    private fun buildDiagonal(columns: IntArray, units: IntArray, tolerance: Double): LuBuildResult.Built? {
        val n = dimension
        val rowOrder = IntArray(n)
        val diagonal = DoubleArray(n)
        val usedRows = BooleanArray(n)
        val pointers = ownedSource.pointers
        for (slot in 0 until n) {
            val unitRow = units[slot]
            val row: Int
            val value: Double
            if (unitRow >= 0) {
                row = unitRow
                value = 1.0
            } else {
                val column = columns[slot]
                val start = pointers[column]
                if (pointers[column + 1] - start != 1) return null
                row = ownedSource.rows[start]
                value = ownedSource.values[start]
            }
            if (usedRows[row] || !value.isFinite() || value == 0.0 || abs(value) < tolerance) return null
            usedRows[row] = true
            rowOrder[slot] = row
            diagonal[slot] = value
        }

        // Distinct singleton rows cannot change the degree of any other column. Fresh elimination
        // takes the columns in slot order and each triangular factor equals its transpose.
        val lower = SparseCscMatrix.wrap(n, n, IntArray(n + 1), IntArray(0), DoubleArray(0))
        val upper = SparseCscMatrix.wrap(n, n, IntArray(n + 1) { it }, IntArray(n) { it }, diagonal)
        val symbolic = SymbolicLu(rowOrder, IntArray(n) { it })
        val factors = LuFactors(columns, units, symbolic, lower, upper, lower, upper)
        val work = LuBuildWork(n, n, n, 0, n.toLong(), 0, 0, 0, n)
        return LuBuildResult.Built(factors, work, LuBuildReport(false, false, false, null, null, work))
    }
}

private class LuBuffers(size: Int) {
    val affectedRows = IntArray(size)
    val affectedColumns = IntArray(size)
    val multipliers = DoubleArray(size)
    val pivotMark = IntArray(size) { -1 }
    val seenEpoch = IntArray(size)
    val compactScratch = IntArray(size)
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
    private val source: SparseCscMatrix,
    private val basisColumns: IntArray,
    private val unitRows: IntArray,
    private val policy: LuPivotPolicy,
    private val proposedOrder: SymbolicLu?,
    private val storage: PackedLuIncidence,
    buffers: LuBuffers,
) {
    private val n = source.rows
    private val rowBuckets = LuCountBuckets(n)
    private val columnBuckets = LuCountBuckets(n)
    private val columnMax = DoubleArray(n) { -1.0 }
    private val rowOrder = IntArray(n)
    private val columnOrder = IntArray(n)
    private val lower = LuEntries()
    private val upper = LuEntries()
    private val affectedRows = buffers.affectedRows
    private val affectedColumns = buffers.affectedColumns
    private val multipliers = buffers.multipliers
    private val pivotMark = buffers.pivotMark
    private val seenEpoch = buffers.seenEpoch
    private var seenEpochCounter = 0
    private var pivotRow = -1
    private var pivotCol = -1
    private var bestRow = -1
    private var bestCol = -1
    private var bestMerit = Long.MAX_VALUE
    private var bestMagnitude = 0.0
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
            var isSingleton = false
            if (proposedOrder != null) {
                val row = proposedOrder.rowOrder[pivots]
                val col = proposedOrder.columnOrder[pivots]
                if (acceptableMagnitude(row, col) <= 0.0) {
                    return rejected(stopReason(LuBuildRejection.NO_USABLE_PIVOT))
                }
                pivotRow = row
                pivotCol = col
            } else if (singleton()) {
                isSingleton = true
            } else {
                if (!inKernel) {
                    inKernel = true
                    kernelDimension = n - pivots
                }
                if (!markowitz()) return rejected(stopReason(LuBuildRejection.NO_USABLE_PIVOT))
            }
            if (!eliminate(pivotRow, pivotCol)) return rejected(stopReason(LuBuildRejection.ARITHMETIC_BREAKDOWN))
            if (isSingleton) singletonPivots++
            rowOrder[pivots] = pivotRow
            columnOrder[pivots] = pivotCol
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
        val totalNnz = countLoadEntries()
        if (totalNnz < 0) return false
        storage.prepareForLoad(totalNnz)
        fillLoadedEntries()
        for (i in n - 1 downTo 0) {
            rowBuckets.move(i, storage.rowLength(i))
            columnBuckets.move(i, storage.colLength(i))
        }
        return true
    }

    private fun countLoadEntries(): Int {
        val colCounts = storage.colEnd
        val rowCounts = storage.rowEnd
        colCounts.fill(0)
        rowCounts.fill(0)
        val srcPointers = source.rawColumnPointers
        val srcRows = source.rawRowIndices
        val srcVals = source.values
        var finite = true
        var totalNnz = 0
        for (j in 0 until n) {
            val unitRow = unitRows[j]
            if (unitRow >= 0) {
                inputEntries++
                if (!reserveEntry()) return -1
                colCounts[j] = 1
                rowCounts[unitRow]++
                totalNnz++
            } else {
                val col = basisColumns[j]
                var count = 0
                for (k in srcPointers[col] until srcPointers[col + 1]) {
                    val value = srcVals[k]
                    inputEntries++
                    if (!value.isFinite()) finite = false
                    if (value != 0.0) {
                        if (!reserveEntry()) break
                        count++
                        rowCounts[srcRows[k]]++
                    }
                }
                colCounts[j] = count
                totalNnz += count
            }
            if (storageStopped || !permitted()) return -1
        }
        return if (finite) totalNnz else -1
    }

    private fun fillLoadedEntries() {
        val srcPointers = source.rawColumnPointers
        val srcRows = source.rawRowIndices
        val srcVals = source.values
        for (j in 0 until n) {
            val unitRow = unitRows[j]
            if (unitRow >= 0) {
                storage.appendLoaded(unitRow, j, 1.0)
            } else {
                val col = basisColumns[j]
                for (k in srcPointers[col] until srcPointers[col + 1]) {
                    val value = srcVals[k]
                    if (value != 0.0) storage.appendLoaded(srcRows[k], j, value)
                }
            }
        }
    }

    private fun singleton(): Boolean {
        var j = columnBuckets.first(1)
        while (j >= 0) {
            val pos = storage.colStart[j]
            val row = storage.colRows[pos]
            val magnitude = abs(storage.colVals[pos])
            candidates++
            if (magnitude > 0.0 && magnitude >= policy.absoluteTolerance) {
                pivotRow = row
                pivotCol = j
                return true
            }
            j = columnBuckets.next(j)
        }
        var i = rowBuckets.first(1)
        while (i >= 0) {
            val column = storage.rowCols[storage.rowStart[i]]
            if (acceptableMagnitude(i, column) > 0.0) {
                pivotRow = i
                pivotCol = column
                return true
            }
            i = rowBuckets.next(i)
        }
        return false
    }

    private fun acceptableMagnitude(row: Int, column: Int): Double {
        candidates++
        val magnitude = abs(storage.columnValue(column, row))
        if (!(magnitude > 0.0 && magnitude >= policy.absoluteTolerance)) return 0.0
        if (storage.colLength(column) == 1) return magnitude
        val cached = columnMax[column]
        if (cached >= 0.0) return if (magnitude >= policy.relativeThreshold * cached) magnitude else 0.0
        if (!permitted()) return 0.0
        return if (magnitude >= policy.relativeThreshold * columnMaximum(column)) magnitude else 0.0
    }

    // Markowitz pivot selection with threshold pivoting: minimise (r - 1)(c - 1) over a bounded search of the
    // sparsest columns and rows. H. M. Markowitz, "The elimination form of the inverse and its application to
    // linear programming", Management Science 3(3), 1957, https://doi.org/10.1287/mnsc.3.3.255.
    private fun markowitz(): Boolean {
        bestRow = -1
        bestCol = -1
        bestMerit = Long.MAX_VALUE
        bestMagnitude = 0.0
        var searched = 0
        for (count in 2..n) {
            var j = columnBuckets.first(count)
            while (j >= 0) {
                if (!permitted()) return false
                scanMarkowitzColumn(j)
                searched++
                if (bestRow >= 0 && searched >= policy.searchLimit) return selectBest()
                j = columnBuckets.next(j)
            }
            var i = rowBuckets.first(count)
            while (i >= 0) {
                if (!scanMarkowitzRow(i, count)) return false
                searched++
                if (bestRow >= 0 && searched >= policy.searchLimit) return selectBest()
                i = rowBuckets.next(i)
            }
            // All smaller counts were inspected. Unvisited entries have merit at least count squared.
            if (bestRow >= 0 && bestMerit <= count.toLong() * count) return selectBest()
        }
        return selectBest()
    }

    private fun scanMarkowitzColumn(j: Int) {
        val start = storage.colStart[j]
        val end = storage.colEnd[j]
        val maxAbs = columnMaximum(j)
        val relativeCutoff = policy.relativeThreshold * maxAbs
        val colRows = storage.colRows
        val colVals = storage.colVals
        candidates = saturatedAdd(candidates, (end - start).toLong())
        for (k in start until end) {
            val value = colVals[k]
            if (!value.isFinite() || value == 0.0) continue
            val magnitude = abs(value)
            if (magnitude >= policy.absoluteTolerance && magnitude >= relativeCutoff) {
                considerAccepted(colRows[k], j, magnitude)
            }
        }
    }

    private fun scanMarkowitzRow(i: Int, count: Int): Boolean {
        val rowCols = storage.rowCols
        val rowEnd = storage.rowEnd[i]
        for (p in storage.rowStart[i] until rowEnd) {
            val column = rowCols[p]
            val merit = (count - 1).toLong() * (storage.colLength(column) - 1)
            if (bestRow >= 0 && merit > bestMerit) continue
            val magnitude = acceptableMagnitude(i, column)
            if (workStopped || cancelled) return false
            if (magnitude > 0.0) considerAccepted(i, column, magnitude)
        }
        return true
    }

    private fun considerAccepted(i: Int, j: Int, magnitude: Double) {
        val merit = (storage.rowLength(i) - 1).toLong() * (storage.colLength(j) - 1)
        val better = when {
            merit != bestMerit -> merit < bestMerit
            magnitude != bestMagnitude -> magnitude > bestMagnitude
            bestRow < 0 -> true
            j != bestCol -> j < bestCol
            else -> i < bestRow
        }
        if (better) {
            bestRow = i
            bestCol = j
            bestMerit = merit
            bestMagnitude = magnitude
        }
    }

    private fun selectBest(): Boolean {
        if (bestRow < 0) return false
        pivotRow = bestRow
        pivotCol = bestCol
        return true
    }

    // Each pass of [eliminate] is its own method: in one body, the per-column Schur loop and the collection loops
    // make C2 compile the whole elimination again on-stack for each loop it enters.
    private fun eliminate(i: Int, j: Int): Boolean {
        val colLen = storage.colLength(j)
        val rowLen = storage.rowLength(i)
        if (colLen == 1 && rowLen == 1) {
            val diagonal = storage.colVals[storage.colStart[j]]
            retirePivot(i, j)
            if (!reserveEntry()) return false
            upper.add(pivots, j, diagonal)
            storage.clearColumn(j)
            storage.clearRow(i)
            return true
        }
        if (colLen == 1) return eliminateColumnSingleton(i, j)
        val diagonal = storage.columnValue(j, i)
        val affectedRowCount = recordMultipliers(i, j, diagonal)
        if (affectedRowCount < 0) return false
        if (rowLen == 1) {
            retirePivot(i, j)
            if (!reserveEntry()) return false
            upper.add(pivots, j, diagonal)
            detachPivotColumn(j, affectedRowCount)
            storage.clearColumn(j)
            storage.clearRow(i)
            return true
        }
        val affectedColumnCount = collectAffectedColumns(i)
        markAffectedRows(affectedRowCount)
        retirePivot(i, j)
        storage.clearRow(i)
        storage.clearColumn(j)
        val ok = applySchurUpdates(i, j, diagonal, affectedRowCount, affectedColumnCount)
        clearAffectedRowMarks(affectedRowCount)
        if (!ok) return false
        detachPivotColumn(j, affectedRowCount)
        return true
    }

    private fun eliminateColumnSingleton(i: Int, j: Int): Boolean {
        val diagonal = storage.colVals[storage.colStart[j]]
        retirePivot(i, j)
        val rowCols = storage.rowCols
        val end = storage.rowEnd[i]
        for (p in storage.rowStart[i] until end) {
            val column = rowCols[p]
            if (!reserveEntry()) return false
            if (column == j) {
                upper.add(pivots, j, diagonal)
            } else {
                val top = storage.removeRowFromColumn(column, i)
                upper.add(pivots, column, top)
                columnBuckets.move(column, storage.colLength(column))
                columnMax[column] = -1.0
            }
        }
        storage.clearColumn(j)
        storage.clearRow(i)
        return true
    }

    private fun retirePivot(row: Int, column: Int) {
        rowBuckets.remove(row)
        columnBuckets.remove(column)
    }

    private fun collectAffectedColumns(i: Int): Int {
        val start = storage.rowStart[i]
        val end = storage.rowEnd[i]
        val count = end - start
        storage.rowCols.copyInto(affectedColumns, 0, start, end)
        return count
    }

    private fun markAffectedRows(affectedRowCount: Int) {
        for (k in 0 until affectedRowCount) pivotMark[affectedRows[k]] = k
    }

    private fun clearAffectedRowMarks(affectedRowCount: Int) {
        for (k in 0 until affectedRowCount) pivotMark[affectedRows[k]] = -1
    }

    // Collects off-diagonal pivot-column rows, writes their multipliers into [multipliers] and the lower factor;
    // returns -1 on a nonfinite multiplier or resource stop.
    private fun recordMultipliers(i: Int, j: Int, diagonal: Double): Int {
        val colRows = storage.colRows
        val colVals = storage.colVals
        val end = storage.colEnd[j]
        var count = 0
        for (p in storage.colStart[j] until end) {
            val row = colRows[p]
            if (row == i) continue
            val multiplier = colVals[p] / diagonal
            if (!multiplier.isFinite()) return -1
            if (!reserveEntry()) return -1
            affectedRows[count] = row
            multipliers[count] = multiplier
            lower.add(row, pivots, multiplier)
            count++
        }
        return count
    }

    private fun applySchurUpdates(
        i: Int,
        j: Int,
        diagonal: Double,
        affectedRowCount: Int,
        affectedColumnCount: Int,
    ): Boolean {
        for (position in 0 until affectedColumnCount) {
            val column = affectedColumns[position]
            if (column == j) {
                if (!reserveEntry()) return false
                upper.add(pivots, j, diagonal)
                continue
            }
            val top = storage.removeRowFromColumn(column, i)
            if (!reserveEntry()) return false
            upper.add(pivots, column, top)
            if (!schurUpdate(column, top, affectedRowCount)) return false
            columnBuckets.move(column, storage.colLength(column))
            // Singleton elimination can retire several entries before any pivot tests this column.
            columnMax[column] = -1.0
        }
        return true
    }

    // Subtract the pivot row's [top] entry times each multiplier from [column]; false on a nonfinite update.
    private fun schurUpdate(column: Int, top: Double, affectedRowCount: Int): Boolean {
        val epoch = nextSeenEpoch()
        val matched = updateExistingEntries(column, top, epoch)
        if (matched < 0) return false
        val fillCount = affectedRowCount - matched
        if (fillCount == 0) return true
        return appendFillEntries(column, top, affectedRowCount, fillCount, epoch)
    }

    private fun updateExistingEntries(column: Int, top: Double, epoch: Int): Int {
        val colRows = storage.colRows
        val colVals = storage.colVals
        val start = storage.colStart[column]
        val end = storage.colEnd[column]
        var write = start
        var matched = 0
        for (read in start until end) {
            val row = colRows[read]
            val value = colVals[read]
            val k = pivotMark[row]
            if (k >= 0) {
                if (!permitted()) return -1
                seenEpoch[k] = epoch
                matched++
                val product = multipliers[k] * top
                val after = value - product
                schurUpdates++
                if (!product.isFinite() || !after.isFinite()) return -1
                if (after == 0.0) {
                    storage.removeColumnFromRow(row, column)
                    storage.colLive--
                    continue
                }
                colRows[write] = row
                colVals[write] = after
                write++
            } else {
                if (write != read) {
                    colRows[write] = row
                    colVals[write] = value
                }
                write++
            }
        }
        for (p in write until end) colRows[p] = -1
        if (write == start) {
            storage.colStart[column] = 0
            storage.colEnd[column] = 0
        } else {
            storage.colEnd[column] = write
        }
        return matched
    }

    private fun appendFillEntries(
        column: Int,
        top: Double,
        affectedRowCount: Int,
        fillCount: Int,
        epoch: Int,
    ): Boolean {
        storage.prepareColumnAppend(column, fillCount)
        val colRows = storage.colRows
        val colVals = storage.colVals
        var pos = storage.colEnd[column]
        for (k in 0 until affectedRowCount) {
            if (seenEpoch[k] == epoch) continue
            if (!permitted()) return false
            val product = multipliers[k] * top
            val after = 0.0 - product
            schurUpdates++
            if (!product.isFinite() || !after.isFinite()) return false
            if (after == 0.0) continue
            if (!reserveEntry()) return false
            val row = affectedRows[k]
            colRows[pos] = row
            colVals[pos] = after
            pos++
            storage.colLive++
            storage.addColumnToRow(row, column)
            fillCreated++
        }
        if (pos > storage.colTail) storage.colTail = pos
        if (storage.colStart[column] == pos) {
            storage.colStart[column] = 0
            storage.colEnd[column] = 0
        } else {
            storage.colEnd[column] = pos
        }
        return true
    }

    private fun nextSeenEpoch(): Int {
        val next = ++seenEpochCounter
        if (next != 0) return next
        seenEpoch.fill(0)
        seenEpochCounter = 1
        return 1
    }

    private fun detachPivotColumn(j: Int, affectedRowCount: Int) {
        for (position in 0 until affectedRowCount) {
            val row = affectedRows[position]
            storage.removeColumnFromRow(row, j)
            rowBuckets.move(row, storage.rowLength(row))
        }
    }

    private fun columnMaximum(column: Int): Double {
        val cached = columnMax[column]
        if (cached >= 0.0) return cached
        val start = storage.colStart[column]
        val end = storage.colEnd[column]
        maximumEntries = saturatedAdd(maximumEntries, (end - start).toLong())
        val colVals = storage.colVals
        var maximum = 0.0
        for (k in start until end) {
            val value = colVals[k]
            if (!value.isFinite()) {
                columnMax[column] = Double.NaN
                return Double.NaN
            }
            val mag = abs(value)
            if (mag > maximum) maximum = mag
        }
        columnMax[column] = maximum
        return maximum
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

    fun matrix(n: Int, rowMap: IntArray?, columnMap: IntArray?, transpose: Boolean = false): SparseCscMatrix {
        val row = IntArray(size) { rowMap?.get(rows[it]) ?: rows[it] }
        val column = IntArray(size) { columnMap?.get(columns[it]) ?: columns[it] }
        return SparseCscMatrix.ofTriplets(
            n,
            n,
            if (transpose) column else row,
            if (transpose) row else column,
            values.copyOf(size),
        )
    }
}
