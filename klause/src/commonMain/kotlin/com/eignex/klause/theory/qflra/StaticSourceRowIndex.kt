package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.holds
import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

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

    fun retain(predicate: (Int) -> Boolean) {
        if (all || indices.isEmpty()) return
        var write = 0
        for (i in 0 until indices.size) {
            val index = indices[i]
            if (predicate(index)) {
                indices[write++] = index
            } else {
                marks[index] = false
            }
        }
        indices.truncateTo(write)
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

    val boolGuardedDisjunctions: List<BoolGuardedDisjunction> =
        if (!hasSourceDisjunctions || model.numBoolVars == 0) emptyList() else collectBoolGuardedDisjunctions()

    val boolGuardedByFactor = MutableIntObjectMap<BoolGuardedDisjunction>(boolGuardedDisjunctions.size).also { index ->
        for (guard in boolGuardedDisjunctions) index.put(guard.factor, guard)
    }

    private val boolGuardVarMask: BooleanArray =
        if (boolGuardedDisjunctions.isEmpty()) {
            BooleanArray(0)
        } else {
            BooleanArray(model.numBoolVars).also { mask ->
                for (guarded in boolGuardedDisjunctions) {
                    for (lit in guarded.activeLits) mask[Lit.variable(lit)] = true
                }
            }
        }

    fun isBoolGuardVar(variable: Int): Boolean =
        variable in boolGuardVarMask.indices && boolGuardVarMask[variable]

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
    private val assertedAsDisequality = BooleanArray(preparedRows.size)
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

    fun recordAsserted(rowIndex: Int, decisionLevel: Int, disequality: Boolean = false) {
        if (sourceAssertionLevels[rowIndex] < 0 && decisionLevel > 0) scopedSourceAssertions.add(rowIndex)
        sourceAssertionLevels[rowIndex] = decisionLevel
        assertedAsDisequality[rowIndex] = disequality
    }

    fun retractAssertions(
        decisionLevel: Int,
        incrementalSourceRows: Boolean,
        node: SearchNode,
        bools: IntArray,
    ): Long {
        if (incrementalSourceRows && !pendingSourceRows.all && pendingSourceRows.size > 0) {
            pendingSourceRows.retain { row ->
                sourceAssertionLevels[row] < 0 && isRowStillActive(row, node, bools)
            }
        }
        var invalidated = 0L
        while (!scopedSourceAssertions.isEmpty()) {
            val index = scopedSourceAssertions.last()
            if (sourceAssertionLevels[index] <= decisionLevel) break
            scopedSourceAssertions.truncateTo(scopedSourceAssertions.size - 1)
            sourceAssertionLevels[index] = -1
            val wasDisequality = assertedAsDisequality[index]
            assertedAsDisequality[index] = false
            if (incrementalSourceRows && isRowStillActive(index, node, bools)) {
                pendingSourceRows.mark(index)
                if (wasDisequality) markPendingDisequality(index)
                invalidated++
            }
        }
        if (indexGuardedDisjunctions.isNotEmpty()) {
            changedIntVars.all = true
        }
        return invalidated
    }

    private fun isRowStillActive(index: Int, node: SearchNode, bools: IntArray): Boolean =
        selects(index, node, bools) && node.rowTruth(preparedRows[index], bools) != null

    // A Boolean-guarded factor is selected through its payload row alone, any other disjunction by a chosen row.
    fun selects(index: Int, node: SearchNode, bools: IntArray): Boolean {
        val prepared = preparedRows[index]
        val guard = boolGuardedByFactor[prepared.address.factor]
            ?: return !prepared.disjunction || prepared.address in node.rowAssertions
        return index == guard.payloadPreparedIndex && guard.isActive(bools)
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
        val seen = if (boolGuardedByFactor.isEmpty()) null else GenerationMarks(numBools)
        val work = IndexWorkPoll(operationAccounting, lpStop)
        var totalRefs = 0
        var recurringCount = 0
        for (index in preparedRows.indices) {
            val prepared = preparedRows[index]
            if (!work.visit(2L)) return false
            val counted = forEachReference(index, seen, work) { variable ->
                counts[variable]++
                totalRefs++
            }
            if (!counted) return false
            if (isRecurring(prepared)) recurringCount++
        }
        val starts = IntArray(numBools + 1)
        var offset = 0
        for (variable in 0 until numBools) {
            if (!work.visit()) return false
            starts[variable] = offset
            offset += counts[variable]
            counts[variable] = starts[variable]
        }
        starts[numBools] = offset
        val rows = IntArray(totalRefs)
        val recurring = IntArray(recurringCount)
        var recurringWrite = 0
        for (index in preparedRows.indices) {
            val prepared = preparedRows[index]
            if (!work.visit()) return false
            val written = forEachReference(index, seen, work) { variable ->
                rows[counts[variable]++] = index
            }
            if (!written) return false
            if (isRecurring(prepared)) recurring[recurringWrite++] = index
        }
        if (!work.visit(recurringCount.toLong() + 1L)) return false
        work.flush()
        sourceRowBoolStarts = starts
        sourceRowBoolRows = rows
        recurringSourceRows = recurring
        pendingSourceRows.all = true
        return true
    }

    // The Booleans whose assignment can change row [index], in first-seen order without duplicates.
    // A Boolean-guarded factor is read through its payload row. Returns false when cancelled.
    private inline fun forEachReference(
        index: Int,
        seen: GenerationMarks?,
        work: IndexWorkPoll,
        action: (Int) -> Unit,
    ): Boolean {
        val prepared = preparedRows[index]
        val lits = if (boolGuardedDisjunctions.isNotEmpty()) {
            boolGuardedByFactor[prepared.address.factor]?.let {
                if (index != it.payloadPreparedIndex) return true
                it.activeLits
            }
        } else {
            null
        }
        val booleans = prepared.booleans
        if (lits == null) {
            for (variable in booleans) {
                if (!work.visit()) return false
                action(variable)
            }
            return true
        }
        val marks = requireNotNull(seen)
        marks.clear()
        for (variable in booleans) {
            if (!work.visit()) return false
            if (marks.add(variable)) action(variable)
        }
        for (lit in lits) {
            if (!work.visit()) return false
            val variable = Lit.variable(lit)
            if (marks.add(variable)) action(variable)
        }
        return true
    }

    // Batches accounting between cancellation checkpoints and flushes before each stop check so work budgets observe
    // visits made inside wide guard scans.
    private class IndexWorkPoll(
        private val accounting: WorkMeter?,
        private val lpStop: LinearOperationCancellation,
    ) {
        private var pending = 0L

        fun visit(units: Long = 1L): Boolean {
            pending += units
            if (--lpStop.polling.remaining > 0) return true
            flush()
            return !lpStop.isCancelled()
        }

        fun flush() {
            if (pending > 0L) {
                accounting?.charge(pending)
                pending = 0L
            }
        }
    }

    private fun isRecurring(prepared: PreparedSourceRow): Boolean = prepared.disjunction &&
        !boolGuardedByFactor.containsKey(prepared.address.factor) && prepared.address.factor !in indexGuardedByFactor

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
            val unassigned = bools[variable] == LIRA_UNASSIGNED
            val from = if (unassigned) 0 else starts[variable]
            val to = if (unassigned) 0 else starts[variable + 1]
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
            if (!unassigned && !pendingSourceRows.all) {
                for (pos in from until to) {
                    val row = rows[pos]
                    if (sourceAssertionLevels[row] < 0) pendingSourceRows.mark(row)
                }
            }
        }
        changedSourceBooleans.clear()
        // Disjunction choices and active disequalities can change without assigning a source Boolean.
        val hasRowAssertions = node.rowAssertions.isNotEmpty()
        operationAccounting?.charge(
            (if (hasRowAssertions) recurringSourceRows.size.toLong() else 0L) + pendingDisequalityRows.size + 1L,
        )
        if (lpStop.poll()) return null
        if (refreshRoot || pendingSourceRows.all) {
            val count = preparedRows.size
            operationAccounting?.charge(count.toLong() * (1L + Int.SIZE_BITS - count.countLeadingZeroBits()))
            if (lpStop.poll()) return null
            return ALL_SOURCE_ROWS_SENTINEL
        }
        if (hasRowAssertions) {
            for (row in recurringSourceRows) {
                if (sourceAssertionLevels[row] < 0 && preparedRows[row].address in node.rowAssertions) {
                    pendingSourceRows.mark(row)
                }
            }
        }
        if (!pendingDisequalityRows.isEmpty()) {
            var write = 0
            for (i in 0 until pendingDisequalityRows.size) {
                val row = pendingDisequalityRows[i]
                if (sourceAssertionLevels[row] >= 0) {
                    pendingDisequalityMarks[row] = false
                    continue
                }
                val prepared = preparedRows[row]
                val boolGuard = boolGuardedByFactor[prepared.address.factor]
                val guardActive = boolGuard == null ||
                    (row == boolGuard.payloadPreparedIndex && boolGuard.isActive(bools))
                val truth = if (guardActive) node.rowTruth(prepared, bools) else null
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
        includeRecurring: Boolean = true,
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
        if (includeRecurring) {
            for (row in recurringSourceRows) add(row)
        }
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

    private fun collectBoolGuardedDisjunctions(): List<BoolGuardedDisjunction> {
        val result = ArrayList<BoolGuardedDisjunction>()
        val activeLits = IntArrayList()
        var i = 0
        while (i < preparedRows.size) {
            val factor = preparedRows[i].address.factor
            var end = i + 1
            while (end < preparedRows.size && preparedRows[end].address.factor == factor) end++
            if (end - i >= 2 && preparedRows[i].disjunction && factor !in indexGuardedByFactor) {
                activeLits.clear()
                var payloadIndex = -1
                var valid = true
                for (pos in i until end) {
                    val guardLit = extractSingleBoolGuardActiveLit(preparedRows[pos].row)
                    if (guardLit != null) {
                        activeLits.add(guardLit)
                    } else if (payloadIndex < 0 && preparedRows[pos].row.activator == LinearRow.ALWAYS) {
                        payloadIndex = pos
                    } else {
                        valid = false
                        break
                    }
                }
                if (valid && payloadIndex >= 0 && !activeLits.isEmpty()) {
                    result += BoolGuardedDisjunction(
                        factor = factor,
                        payloadRow = preparedRows[payloadIndex].address.row,
                        activeLits = activeLits.toIntArray(),
                        payloadPreparedIndex = payloadIndex,
                    )
                }
            }
            i = end
        }
        return result
    }

    private fun extractSingleBoolGuardActiveLit(row: LinearRow): Int? {
        if (row.activator != LinearRow.ALWAYS || row.size != 1) return null
        val ref = row.ref(0)
        if (!Term.isBool(ref)) return null
        val constants = row.constants as? IntegerConstants ?: return null
        val lit = Term.lit(ref)
        if (Lit.variable(lit) !in 0 until model.numBoolVars) return null
        val holdsTrue = row.relation.holds(constants.coeff(0).compareTo(constants.bound), row.strict)
        val holdsFalse = row.relation.holds(0L.compareTo(constants.bound), row.strict)
        return when {
            holdsTrue && !holdsFalse -> Lit.negate(lit)
            !holdsTrue && holdsFalse -> lit
            else -> null
        }
    }

    companion object {
        val EMPTY_INT_ARRAY = intArrayOf()
        val ALL_SOURCE_ROWS_SENTINEL = intArrayOf()
    }
}
