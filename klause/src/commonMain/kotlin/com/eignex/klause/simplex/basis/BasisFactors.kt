package com.eignex.klause.simplex.basis

import com.eignex.util.linalg.SparseMatrix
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
    val proposedWork: LuBuildWork?,
    val selectedWork: LuBuildWork,
    val dense: Boolean = false,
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
    private var retainedBuffers: LuBuffers? = null
    private var retainedIncidence: PackedLuIncidence? = null
    private var scratchInUse = false

    fun fork(): BasisFactors = BasisFactors(ownedSource)

    fun build(basisColumns: IntArray, policy: LuPivotPolicy = LuPivotPolicy()): LuBuildResult =
        build(basisColumns, IntArray(dimension) { -1 }, policy)

    @Suppress("LongMethod", "CyclomaticComplexMethod", "ReturnCount")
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
        val reuseScratch = !scratchInUse
        if (reuseScratch) scratchInUse = true
        val buffers = if (reuseScratch) {
            retainedBuffers ?: LuBuffers(dimension).also { retainedBuffers = it }
        } else {
            LuBuffers(dimension)
        }
        var incidence = if (reuseScratch) retainedIncidence.also { retainedIncidence = null } else null
        try {
            fun attempt(order: SymbolicLu?): LuAttemptResult {
                val active = incidence?.also { it.reset() } ?: PackedLuIncidence(dimension, buffers.compactScratch)
                incidence = null
                val result = try {
                    LuConstruction(source, columns, units, policy, order, active, buffers).build()
                } finally {
                    incidence = active
                }
                return result
            }

            val proposal = proposedOrder?.let { copyOrderProposal(it, dimension) }
            if (proposal != null) {
                val proposed = attempt(proposal)
                if (proposed is LuAttemptResult.Built) {
                    return proposed.result(LuBuildReport(true, true, false, null, proposed.work))
                }
                val fallback = attempt(null)
                return fallback.result(LuBuildReport(true, false, true, proposed.work, fallback.work))
            }
            if (proposedOrder != null) {
                val fallback = attempt(null)
                return fallback.result(LuBuildReport(true, false, true, EMPTY_LU_BUILD_WORK, fallback.work))
            }
            val fresh = attempt(null)
            return fresh.result(LuBuildReport(false, false, false, null, fresh.work))
        } finally {
            if (reuseScratch) {
                incidence?.reset()
                retainedIncidence = incidence
                scratchInUse = false
            }
        }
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
        val lower = SparseMatrix.wrap(n, n, IntArray(n + 1), IntArray(0), DoubleArray(0))
        val upper = SparseMatrix.wrap(n, n, IntArray(n + 1) { it }, IntArray(n) { it }, diagonal)
        val symbolic = SymbolicLu(rowOrder, IntArray(n) { it })
        val factors = LuFactors(columns, units, symbolic, lower, upper, lower, upper)
        val work = LuBuildWork(n, n, n, 0, n.toLong(), 0, 0, 0, n)
        return LuBuildResult.Built(factors, work, LuBuildReport(false, false, false, null, work))
    }
}

private class LuBuffers(size: Int) {
    val affectedRows = IntArray(size)
    val affectedColumns = IntArray(size)
    val multipliers = DoubleArray(size)
    val pivotMark = IntArray(size) { -1 }
    val seenEpoch = IntArray(size)
    val compactScratch = IntArray(size)
    val columnMax = DoubleArray(size)
    val rowBuckets = LuCountBuckets(size)
    val columnBuckets = LuCountBuckets(size)
    val lowerTranspose = LuEntries()
    val upper = LuEntries()
    val scatterCounts = IntArray(size + 1)
    val denseRowOffsets = IntArray(size)
    var denseBlock = DoubleArray(0)

    fun reset() {
        pivotMark.fill(-1)
        seenEpoch.fill(0)
        columnMax.fill(-1.0)
        rowBuckets.reset()
        columnBuckets.reset()
        lowerTranspose.clear()
        upper.clear()
    }

    fun acquireDenseBlock(entries: Int): DoubleArray {
        if (denseBlock.size < entries) denseBlock = DoubleArray(entries)
        denseBlock.fill(0.0, 0, entries)
        return denseBlock
    }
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
    private val storage: PackedLuIncidence,
    buffers: LuBuffers,
) {
    private val n = source.rows
    private val buffers = buffers.also { it.reset() }
    private val rowBuckets = this.buffers.rowBuckets
    private val columnBuckets = this.buffers.columnBuckets
    private val columnMax = this.buffers.columnMax
    private val rowOrder = IntArray(n)
    private val columnOrder = IntArray(n)
    private val lowerTranspose = this.buffers.lowerTranspose
    private val upper = this.buffers.upper
    private val affectedRows = this.buffers.affectedRows
    private val affectedColumns = this.buffers.affectedColumns
    private val multipliers = this.buffers.multipliers
    private val pivotMark = this.buffers.pivotMark
    private val seenEpoch = this.buffers.seenEpoch
    private var seenEpochCounter = 0
    private var pivotRow = -1
    private var pivotCol = -1
    private var bestRow = -1
    private var bestCol = -1
    private var bestMerit = Long.MAX_VALUE
    private var bestMagnitude = 0.0
    private var inputEntries = 0
    private var maxLoadedColumnLength = 0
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
            2L * (lowerTranspose.size + upper.size)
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

    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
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
            } else {
                val peeled = if (maxLoadedColumnLength >= BATCH_COLUMN_SINGLETON_MIN_COL_LEN) {
                    peelColumnSingletons()
                } else {
                    0
                }
                if (peeled < 0) return rejected(stopReason(LuBuildRejection.WORK))
                if (peeled > 0) continue
                if (singleton()) {
                    isSingleton = true
                } else {
                    val remaining = n - pivots
                    if (!inKernel) {
                        inKernel = true
                        kernelDimension = remaining
                    }
                    if (shouldSwitchToDenseSchur(remaining)) {
                        val failure = finishDenseSchur(remaining)
                        if (failure != null) return rejected(failure)
                        break
                    }
                    if (!markowitz()) return rejected(stopReason(LuBuildRejection.NO_USABLE_PIVOT))
                }
            }
            if (!eliminate(pivotRow, pivotCol)) return rejected(stopReason(LuBuildRejection.ARITHMETIC_BREAKDOWN))
            if (isSingleton) singletonPivots++
            rowOrder[pivots] = pivotRow
            columnOrder[pivots] = pivotCol
            pivots++
        }
        val symbolic = SymbolicLu(rowOrder, columnOrder)
        val counts = buffers.scatterCounts
        // Entries were appended in non-decreasing pivot order, so two linear counting scatters produce
        // strictly ascending CSC indices for both each factor and its transpose without sorting.
        val (lt, l) = lowerTranspose.buildPair(n, symbolic.rowPosition, counts)
        val (u, ut) = upper.buildPair(n, symbolic.columnPosition, counts)
        return LuAttemptResult.Built(LuFactors(basisColumns, unitRows, symbolic, l, u, lt, ut), work())
    }

    // Peels a full wave of length-1 columns at once so each touched column is compacted in a single
    // O(nnz(col)) pass instead of O(nnz(col)^2) repeated linear scans when dense columns intersect
    // thousands of unit/singleton rows.
    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun peelColumnSingletons(): Int {
        if (columnBuckets.first(1) < 0) return 0
        val waveStart = pivots
        var touchedCols = 0
        val epoch = nextSeenEpoch()
        try {
            var j = columnBuckets.first(1)
            while (j >= 0) {
                val nextJ = columnBuckets.next(j)
                val pos = storage.colStart[j]
                val row = storage.colRows[pos]
                if (pivotMark[row] < 0) {
                    val value = storage.colVals[pos]
                    val magnitude = abs(value)
                    candidates++
                    if (magnitude > 0.0 && magnitude >= policy.absoluteTolerance) {
                        if (!permitted() || !reserveEntry()) return -1
                        val p = pivots
                        pivotMark[row] = p
                        rowOrder[p] = row
                        columnOrder[p] = j
                        retirePivot(row, j)
                        upper.add(p, j, value)
                        storage.clearColumn(j)
                        val rEnd = storage.rowEnd[row]
                        val rCols = storage.rowCols
                        for (k in storage.rowStart[row] until rEnd) {
                            val col = rCols[k]
                            if (col != j && seenEpoch[col] != epoch) {
                                seenEpoch[col] = epoch
                                affectedColumns[touchedCols++] = col
                            }
                        }
                        storage.clearRow(row)
                        singletonPivots++
                        pivots++
                    }
                }
                j = nextJ
            }
            if (pivots == waveStart) return 0
            for (idx in 0 until touchedCols) {
                val col = affectedColumns[idx]
                if (!columnBuckets.isActive(col)) continue
                if (!permitted()) return -1
                val ok = storage.removeMarkedRowsFromColumn(col, pivotMark) { piv, value ->
                    if (!reserveEntry()) {
                        false
                    } else {
                        upper.add(piv, col, value)
                        true
                    }
                }
                if (!ok) return -1
                columnBuckets.move(col, storage.colLength(col))
                columnMax[col] = -1.0
            }
            return pivots - waveStart
        } finally {
            for (p in waveStart until pivots) pivotMark[rowOrder[p]] = -1
        }
    }

    private fun shouldSwitchToDenseSchur(remaining: Int): Boolean {
        if (n < DENSE_SCHUR_MIN_BASIS_DIM || remaining !in DENSE_SCHUR_MIN_REMAINING..DENSE_SCHUR_MAX_REMAINING) {
            return false
        }
        val area = remaining.toDouble() * remaining.toDouble()
        return storage.colLive.toDouble() >= DENSE_SCHUR_DENSITY * area
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun finishDenseSchur(rem: Int): LuBuildRejection? {
        val activeRows = affectedRows
        val activeCols = affectedColumns
        var rCount = 0
        var cCount = 0
        for (i in 0 until n) {
            if (rowBuckets.isActive(i)) {
                pivotMark[i] = rCount
                activeRows[rCount++] = i
            }
            if (columnBuckets.isActive(i)) {
                activeCols[cCount++] = i
            }
        }
        if (rCount != rem || cCount != rem) {
            for (k in 0 until rCount) pivotMark[activeRows[k]] = -1
            return LuBuildRejection.NO_USABLE_PIVOT
        }
        val dense = buffers.acquireDenseBlock(rem * rem)
        val initialLive = storage.colLive
        val entriesBefore = lowerTranspose.size + upper.size
        val colRows = storage.colRows
        val colVals = storage.colVals
        for (j in 0 until rem) {
            val col = activeCols[j]
            for (p in storage.colStart[col] until storage.colEnd[col]) {
                val localRow = pivotMark[colRows[p]]
                dense[localRow * rem + j] = colVals[p]
            }
        }
        for (k in 0 until rem) pivotMark[activeRows[k]] = -1

        val rowOff = buffers.denseRowOffsets
        for (r in 0 until rem) rowOff[r] = r * rem
        val absTol = policy.absoluteTolerance

        for (k in 0 until rem) {
            if (!permitted()) return stopReason(LuBuildRejection.WORK)
            var bestRow = k
            var bestMag = 0.0
            for (r in k until rem) {
                val raw = dense[rowOff[r] + k]
                if (!raw.isFinite()) return LuBuildRejection.ARITHMETIC_BREAKDOWN
                val mag = abs(raw)
                if (mag > bestMag) {
                    bestMag = mag
                    bestRow = r
                }
            }
            candidates = saturatedAdd(candidates, (rem - k).toLong())
            if (bestMag == 0.0 || bestMag < absTol) {
                // Column k is numerically zero in the remaining block: search trailing columns for a nonzero pivot.
                var bestCol = -1
                for (j in k + 1 until rem) {
                    for (r in k until rem) {
                        val raw = dense[rowOff[r] + j]
                        if (!raw.isFinite()) return LuBuildRejection.ARITHMETIC_BREAKDOWN
                        val mag = abs(raw)
                        if (mag > bestMag) {
                            bestMag = mag
                            bestRow = r
                            bestCol = j
                        }
                    }
                }
                candidates = saturatedAdd(candidates, (rem - k).toLong() * (rem - k - 1).toLong())
                if (bestCol < 0 || bestMag == 0.0 || bestMag < absTol) {
                    return LuBuildRejection.NO_USABLE_PIVOT
                }
                val tmpCol = activeCols[k]
                activeCols[k] = activeCols[bestCol]
                activeCols[bestCol] = tmpCol
                for (r in k until rem) {
                    val off = rowOff[r]
                    val tmpVal = dense[off + k]
                    dense[off + k] = dense[off + bestCol]
                    dense[off + bestCol] = tmpVal
                }
            }
            if (bestRow != k) {
                val tmpOff = rowOff[k]
                rowOff[k] = rowOff[bestRow]
                rowOff[bestRow] = tmpOff
                val tmpRow = activeRows[k]
                activeRows[k] = activeRows[bestRow]
                activeRows[bestRow] = tmpRow
            }
            val kOff = rowOff[k]
            val pivot = dense[kOff + k]
            if (!pivot.isFinite() || pivot == 0.0 || abs(pivot) < absTol) {
                return LuBuildRejection.NO_USABLE_PIVOT
            }
            val pivotIdx = pivots
            rowOrder[pivotIdx] = activeRows[k]
            columnOrder[pivotIdx] = activeCols[k]
            for (j in k until rem) {
                val uVal = dense[kOff + j]
                if (!uVal.isFinite()) return LuBuildRejection.ARITHMETIC_BREAKDOWN
                if (j == k || uVal != 0.0) {
                    if (!reserveEntry()) return stopReason(LuBuildRejection.STORAGE)
                    upper.add(pivotIdx, activeCols[j], uVal)
                }
            }
            val tail = rem - k - 1
            for (r in k + 1 until rem) {
                val rOff = rowOff[r]
                val entry = dense[rOff + k]
                if (entry == 0.0) continue
                val mult = entry / pivot
                if (!mult.isFinite()) return LuBuildRejection.ARITHMETIC_BREAKDOWN
                if (!reserveEntry()) return stopReason(LuBuildRejection.STORAGE)
                lowerTranspose.add(pivotIdx, activeRows[r], mult)
                var j = k + 1
                while (j < rem) {
                    dense[rOff + j] -= mult * dense[kOff + j]
                    j++
                }
                schurUpdates += tail.toLong()
            }
            pivots++
        }
        val netFill = (lowerTranspose.size + upper.size) - entriesBefore - initialLive
        if (netFill > 0) fillCreated += netFill.toLong()
        return null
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
        val srcPointers = source.colPointers
        val srcRows = source.rowIndices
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
                if (count > maxLoadedColumnLength) maxLoadedColumnLength = count
                totalNnz += count
            }
            if (storageStopped || !permitted()) return -1
        }
        return if (finite) totalNnz else -1
    }

    private fun fillLoadedEntries() {
        val srcPointers = source.colPointers
        val srcRows = source.rowIndices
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

    @Suppress("ReturnCount")
    private fun acceptableMagnitude(row: Int, column: Int): Double {
        candidates++
        if (storage.colLength(column) == 1) {
            val pos = storage.colStart[column]
            if (storage.colRows[pos] != row) return 0.0
            val magnitude = abs(storage.colVals[pos])
            return if (magnitude > 0.0 && magnitude >= policy.absoluteTolerance) magnitude else 0.0
        }
        val cached = columnMax[column]
        if (cached >= 0.0) {
            val magnitude = abs(storage.columnValue(column, row))
            if (!(magnitude > 0.0 && magnitude >= policy.absoluteTolerance)) return 0.0
            return if (magnitude >= policy.relativeThreshold * cached) magnitude else 0.0
        }
        if (!permitted()) return 0.0
        // Single pass finds both the entry at `row` and the column maximum when `columnMax` is uncached.
        val start = storage.colStart[column]
        val end = storage.colEnd[column]
        maximumEntries = saturatedAdd(maximumEntries, (end - start).toLong())
        val colRows = storage.colRows
        val colVals = storage.colVals
        var maximum = 0.0
        var magnitude = 0.0
        for (k in start until end) {
            val value = colVals[k]
            if (!value.isFinite()) {
                columnMax[column] = Double.NaN
                return 0.0
            }
            val mag = abs(value)
            if (mag > maximum) maximum = mag
            if (colRows[k] == row) magnitude = mag
        }
        columnMax[column] = maximum
        if (!(magnitude > 0.0 && magnitude >= policy.absoluteTolerance)) return 0.0
        return if (magnitude >= policy.relativeThreshold * maximum) magnitude else 0.0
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

    // Each pass of `eliminate` is its own method: in one body, the per-column Schur loop and the collection loops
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

    // Collects off-diagonal pivot-column rows, writes their multipliers into `multipliers` and the lower factor;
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
            lowerTranspose.add(pivots, row, multiplier)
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

    // Subtract the pivot row's `top` entry times each multiplier from `column`; false on a nonfinite update.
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
        schurUpdates, fillCreated, lowerTranspose.size + upper.size,
    )

    private fun rejected(reason: LuBuildRejection) = LuAttemptResult.Rejected(reason, work())
}

private class LuEntries {
    private var rows = IntArray(16)
    private var columns = IntArray(16)
    private var values = DoubleArray(16)
    private var rowsOrdered = true
    private var lastRow = -1
    var size: Int = 0
        private set

    fun clear() {
        size = 0
        rowsOrdered = true
        lastRow = -1
    }

    fun add(row: Int, column: Int, value: Double) {
        val at = size
        if (at == values.size) {
            val next = at * 2
            rows = rows.copyOf(next)
            columns = columns.copyOf(next)
            values = values.copyOf(next)
        }
        if (row < lastRow) rowsOrdered = false
        lastRow = row
        rows[at] = row
        columns[at] = column
        values[at] = value
        size = at + 1
    }

    // Returns (byTarget, byPivot) where `byTarget` has columns `targetPosition[columns[e]]` and strictly
    // ascending rows `rows[e]`, and `byPivot` is its transpose with strictly ascending column indices.
    fun buildPair(n: Int, targetPosition: IntArray, counts: IntArray): Pair<SparseMatrix, SparseMatrix> {
        val count = size
        counts.fill(0, 0, n + 1)
        for (e in 0 until count) counts[targetPosition[columns[e]] + 1]++
        for (c in 1..n) counts[c] += counts[c - 1]
        val byTargetPointers = counts.copyOf(n + 1)
        val byTargetRows = IntArray(count)
        val byTargetVals = DoubleArray(count)
        for (e in 0 until count) {
            val c = targetPosition[columns[e]]
            val at = counts[c]++
            byTargetRows[at] = rows[e]
            byTargetVals[at] = values[e]
        }

        counts.fill(0, 0, n + 1)
        for (e in 0 until count) counts[byTargetRows[e] + 1]++
        for (p in 1..n) counts[p] += counts[p - 1]
        val byPivotPointers = counts.copyOf(n + 1)
        val byPivotRows = IntArray(count)
        val byPivotVals = DoubleArray(count)
        for (c in 0 until n) {
            for (k in byTargetPointers[c] until byTargetPointers[c + 1]) {
                val p = byTargetRows[k]
                val at = counts[p]++
                byPivotRows[at] = c
                byPivotVals[at] = byTargetVals[k]
            }
        }
        if (!rowsOrdered) {
            byTargetPointers.copyInto(counts, 0, 0, n + 1)
            for (p in 0 until n) {
                for (k in byPivotPointers[p] until byPivotPointers[p + 1]) {
                    val c = byPivotRows[k]
                    val at = counts[c]++
                    byTargetRows[at] = p
                    byTargetVals[at] = byPivotVals[k]
                }
            }
        }
        val byTarget = SparseMatrix.wrap(n, n, byTargetPointers, byTargetRows, byTargetVals)
        val byPivot = SparseMatrix.wrap(n, n, byPivotPointers, byPivotRows, byPivotVals)
        return byTarget to byPivot
    }
}
