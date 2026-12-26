package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList

// Distinct indices in marking order. While `all` is set, every index is pending and `mark` records nothing.
internal class PendingIndices(capacity: Int, var all: Boolean) {
    private val marks = BooleanArray(capacity)
    private val indices = IntArrayList()
    val size: Int get() = indices.size

    operator fun get(position: Int): Int = indices[position]

    fun mark(index: Int) {
        if (!all && !marks[index]) {
            marks[index] = true
            indices.add(index)
        }
    }

    fun clear() {
        all = false
        for (i in 0 until indices.size) marks[indices[i]] = false
        indices.clear()
    }
}

// Static Problem row index tracking Boolean-to-row occurrence lists, index-guarded disjunctions,
// scoped row assertion depths, and incremental dirty-row sets for ExactLiraSearchComponent.
internal class StaticSourceRowIndex(
    private val model: Problem,
    val preparedRows: List<PreparedSourceRow>,
    hasSourceDisjunctions: Boolean,
) {
    val indexGuardedDisjunctions: List<IndexGuardedDisjunction> =
        if (!hasSourceDisjunctions || model.numIntVars == 0) emptyList() else collectIndexGuardedDisjunctions()

    val indexGuardedByFactor: Map<Int, IndexGuardedDisjunction> =
        if (indexGuardedDisjunctions.isEmpty()) emptyMap() else indexGuardedDisjunctions.associateBy { it.factor }

    val indexGuardedByIntVar: Array<ArrayList<IndexGuardedDisjunction>?> =
        if (indexGuardedDisjunctions.isEmpty()) {
            emptyArray()
        } else {
            arrayOfNulls<ArrayList<IndexGuardedDisjunction>>(model.numIntVars).also { buckets ->
                for (guarded in indexGuardedDisjunctions) {
                    val intVar = guarded.intVar
                    if (intVar in buckets.indices) {
                        (buckets[intVar] ?: ArrayList<IndexGuardedDisjunction>().also { buckets[intVar] = it })
                            .add(guarded)
                    }
                }
            }
        }

    val changedIntVars = PendingIndices(model.numIntVars, all = indexGuardedDisjunctions.isNotEmpty())
    val rowIndexByAddress: Map<RowAddress, Int> by lazy {
        HashMap<RowAddress, Int>(preparedRows.size).also { map ->
            for (index in preparedRows.indices) map[preparedRows[index].address] = index
        }
    }
    val sourceAssertionLevels = IntArray(preparedRows.size) { -1 }
    val scopedSourceAssertions = IntArrayList()
    var sourceRowBoolStarts: IntArray? = null
        private set
    private var sourceRowBoolRows: IntArray = EMPTY_INT_ARRAY
    var recurringSourceRows: IntArray = EMPTY_INT_ARRAY
        private set
    val pendingDisequalityRows = IntArrayList()
    private val pendingDisequalityMarks = BooleanArray(preparedRows.size)
    private val changedSourceBooleans = IntArrayList()
    private val changedSourceBooleanMarks = BooleanArray(model.numBoolVars)
    val pendingSourceRows = PendingIndices(preparedRows.size, all = false)
    private var recheckRowStamps: IntArray = EMPTY_INT_ARRAY
    private var recheckStamp = 0
    private val recheckRows = IntArrayList()

    fun markChangedIntVar(variable: Int) {
        if (indexGuardedDisjunctions.isEmpty() || variable !in 0 until model.numIntVars) return
        changedIntVars.mark(variable)
    }

    fun markPendingDisequality(row: Int) {
        if (!pendingDisequalityMarks[row]) {
            pendingDisequalityMarks[row] = true
            pendingDisequalityRows.add(row)
        }
    }

    fun markChangedSourceBoolean(variable: Int) {
        if (!changedSourceBooleanMarks[variable]) {
            changedSourceBooleanMarks[variable] = true
            changedSourceBooleans.add(variable)
        }
    }

    fun markPendingAddress(address: RowAddress) {
        rowIndexByAddress[address]?.let { pendingSourceRows.mark(it) }
    }

    fun recordAsserted(rowIndex: Int, decisionLevel: Int) {
        if (sourceAssertionLevels[rowIndex] < 0 && decisionLevel > 0) scopedSourceAssertions.add(rowIndex)
        sourceAssertionLevels[rowIndex] = decisionLevel
    }

    fun retractAssertions(decisionLevel: Int, incrementalSourceRows: Boolean): Long {
        var invalidated = 0L
        while (!scopedSourceAssertions.isEmpty()) {
            val index = scopedSourceAssertions.last()
            if (sourceAssertionLevels[index] <= decisionLevel) break
            scopedSourceAssertions.truncateTo(scopedSourceAssertions.size - 1)
            sourceAssertionLevels[index] = -1
            if (incrementalSourceRows) {
                pendingSourceRows.mark(index)
                invalidated++
            }
        }
        if (indexGuardedDisjunctions.isNotEmpty()) {
            changedIntVars.all = true
        }
        return invalidated
    }

    fun releaseRecheckBuffers() {
        recheckRowStamps = EMPTY_INT_ARRAY
        recheckRows.clear()
    }

    fun ensureSourceRowIndex(
        operationAccounting: WorkMeter?,
        lpStop: LinearOperationCancellation,
    ): Boolean {
        if (sourceRowBoolStarts != null) return true
        val numBools = model.numBoolVars
        val counts = IntArray(numBools)
        var totalRefs = 0
        var recurringCount = 0
        for (prepared in preparedRows) {
            operationAccounting?.charge(2L + prepared.booleans.size)
            if (lpStop.poll()) return false
            for (variable in prepared.booleans) counts[variable]++
            totalRefs += prepared.booleans.size
            val indexGuarded = prepared.address.factor in indexGuardedByFactor
            if (prepared.disjunction && !indexGuarded) {
                recurringCount++
            }
        }
        val starts = IntArray(numBools + 1)
        var nonEmptyBools = 0
        var offset = 0
        for (variable in 0 until numBools) {
            starts[variable] = offset
            val count = counts[variable]
            if (count > 0) nonEmptyBools++
            offset += count
            counts[variable] = starts[variable]
        }
        starts[numBools] = offset
        val rows = IntArray(totalRefs)
        val recurring = IntArray(recurringCount)
        var recurringWrite = 0
        for (index in preparedRows.indices) {
            val prepared = preparedRows[index]
            for (variable in prepared.booleans) rows[counts[variable]++] = index
            val indexGuarded = prepared.address.factor in indexGuardedByFactor
            if (prepared.disjunction && !indexGuarded) {
                recurring[recurringWrite++] = index
            }
        }
        operationAccounting?.charge(preparedRows.size.toLong() + nonEmptyBools + recurringCount + 1L)
        if (lpStop.poll()) return false
        sourceRowBoolStarts = starts
        sourceRowBoolRows = rows
        recurringSourceRows = recurring
        pendingSourceRows.all = true
        return true
    }

    fun sourceRowsToAssert(
        refreshRoot: Boolean,
        node: SearchNode,
        bools: IntArray,
        operationAccounting: WorkMeter?,
        lpStop: LinearOperationCancellation,
    ): IntArray? {
        if (!ensureSourceRowIndex(operationAccounting, lpStop)) return null
        val starts = requireNotNull(sourceRowBoolStarts)
        val rows = sourceRowBoolRows
        var index = 0
        while (index < changedSourceBooleans.size) {
            val variable = changedSourceBooleans[index++]
            val from = starts[variable]
            val to = starts[variable + 1]
            val rowCount = to - from
            operationAccounting?.charge(rowCount.toLong() + 1L)
            if (lpStop.poll()) {
                for (done in 0 until index - 1) changedSourceBooleanMarks[changedSourceBooleans[done]] = false
                if (index > 1) {
                    val remaining = changedSourceBooleans.size - (index - 1)
                    for (k in 0 until remaining) changedSourceBooleans[k] = changedSourceBooleans[index - 1 + k]
                    changedSourceBooleans.truncateTo(remaining)
                }
                return null
            }
            changedSourceBooleanMarks[variable] = false
            if (!pendingSourceRows.all) {
                for (pos in from until to) pendingSourceRows.mark(rows[pos])
            }
        }
        changedSourceBooleans.clear()
        // Disjunction choices and active disequalities can change without assigning a source Boolean.
        operationAccounting?.charge(recurringSourceRows.size.toLong() + pendingDisequalityRows.size + 1L)
        if (lpStop.poll()) return null
        if (refreshRoot || pendingSourceRows.all) {
            val count = preparedRows.size
            operationAccounting?.charge(count.toLong() * (1L + Int.SIZE_BITS - count.countLeadingZeroBits()))
            if (lpStop.poll()) return null
            return ALL_SOURCE_ROWS_SENTINEL
        }
        for (row in recurringSourceRows) pendingSourceRows.mark(row)
        if (!pendingDisequalityRows.isEmpty()) {
            var write = 0
            for (i in 0 until pendingDisequalityRows.size) {
                val row = pendingDisequalityRows[i]
                val prepared = preparedRows[row]
                val truth = node.rowTruth(prepared, bools)
                val stillDisequality = truth != null &&
                    ((prepared.row.relation == LinearOp.NE && truth) ||
                        (prepared.row.relation == LinearOp.EQ && !truth))
                if (stillDisequality) {
                    pendingDisequalityRows[write++] = row
                    pendingSourceRows.mark(row)
                } else {
                    pendingDisequalityMarks[row] = false
                }
            }
            pendingDisequalityRows.truncateTo(write)
        }
        val count = pendingSourceRows.size
        operationAccounting?.charge(count.toLong() * (1L + Int.SIZE_BITS - count.countLeadingZeroBits()))
        if (lpStop.poll()) return null
        return IntArray(count) { pendingSourceRows[it] }.apply { sort() }
    }

    // Rows whose comparison can differ from the one checked at [fromTrail]. Null when stopped.
    fun changedSourceRows(
        fromTrail: Int,
        boolTrail: IntArrayList,
        starts: IntArray,
        operationAccounting: WorkMeter?,
        lpStop: LinearOperationCancellation,
    ): IntArrayList? {
        val rows = sourceRowBoolRows
        var stamps = recheckRowStamps
        if (stamps.size < preparedRows.size) {
            stamps = IntArray(preparedRows.size)
            recheckRowStamps = stamps
            recheckStamp = 0
        }
        var stamp = ++recheckStamp
        if (stamp == 0) {
            stamps.fill(0)
            stamp = ++recheckStamp
        }
        recheckRows.clear()
        fun add(row: Int) {
            if (stamps[row] != stamp) {
                stamps[row] = stamp
                recheckRows.add(row)
            }
        }
        val delta = boolTrail.size - fromTrail
        operationAccounting?.charge(delta.toLong() + 1L)
        for (pos in fromTrail until boolTrail.size) {
            val variable = boolTrail[pos]
            val from = starts[variable]
            val to = starts[variable + 1]
            operationAccounting?.charge((to - from).toLong() + 1L)
            if (lpStop.poll()) return null
            for (entry in from until to) add(rows[entry])
        }
        for (row in recurringSourceRows) add(row)
        for (i in 0 until pendingDisequalityRows.size) add(pendingDisequalityRows[i])
        return recheckRows
    }

    private fun collectIndexGuardedDisjunctions(): List<IndexGuardedDisjunction> {
        val result = ArrayList<IndexGuardedDisjunction>()
        var i = 0
        while (i < preparedRows.size) {
            val factor = preparedRows[i].address.factor
            var end = i + 1
            while (end < preparedRows.size && preparedRows[end].address.factor == factor) end++
            if (end - i == 2 && preparedRows[i].disjunction) {
                extractIndexGuard(preparedRows[i], preparedRows[i + 1], i + 1)?.let { result += it }
                    ?: extractIndexGuard(preparedRows[i + 1], preparedRows[i], i)?.let { result += it }
            }
            i = end
        }
        return result
    }

    private fun extractIndexGuard(
        guard: PreparedSourceRow,
        payload: PreparedSourceRow,
        payloadIndex: Int,
    ): IndexGuardedDisjunction? {
        val guardRow = guard.row
        if (guardRow.activator != LinearRow.ALWAYS || guardRow.relation != LinearOp.NE || guardRow.size != 1) {
            return null
        }
        val ref = guardRow.ref(0)
        if (!Term.isInt(ref)) return null
        val constants = guardRow.constants as? IntegerConstants ?: return null
        val coeff = constants.coeff(0)
        val value = when {
            coeff == 1L -> constants.bound
            coeff == -1L && constants.bound != Long.MIN_VALUE -> -constants.bound
            else -> return null
        }
        val payloadRow = payload.row
        if (payloadRow.activator != LinearRow.ALWAYS || payload.booleans.isNotEmpty() ||
            payloadRow.relation == LinearOp.NE
        ) return null
        return IndexGuardedDisjunction(
            payload.address.factor,
            payload.address.row,
            Term.intVar(ref),
            value,
            payloadIndex,
        )
    }

    companion object {
        val EMPTY_INT_ARRAY = intArrayOf()
        val ALL_SOURCE_ROWS_SENTINEL = intArrayOf()
    }
}
