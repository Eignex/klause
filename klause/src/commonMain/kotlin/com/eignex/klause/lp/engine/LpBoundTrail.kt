package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.klause.util.pollStop
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

private val EMPTY_INT_ARRAY = intArrayOf()

internal sealed interface LpBoundBatchResult {
    val count: Int

    data class Applied(override val count: Int) : LpBoundBatchResult
    data class Conflict(override val count: Int, val reason: LpBoundConflict) : LpBoundBatchResult
    data class Declined(override val count: Int) : LpBoundBatchResult
}

internal class LpBoundTrail(initial: LpExactState) {
    constructor(initial: ExactLpModel) : this(LpExactState(initial))

    var state: LpExactState = initial
        private set

    fun push(token: ExecutionControl = ExecutionControl.Never): Boolean {
        if (token() || state.depth == Int.MAX_VALUE) return false
        val depth = state.depth
        val marks = state.copyScopeMarks(depth + 1)
        marks[depth] = state.assertionTrail.size
        val next = snapshot(scopes = marks, sharedPrefixHint = state.assertionTrail.size)
        return commit(next, token)
    }

    fun pushToDepth(targetDepth: Int, token: ExecutionControl, onAdditionalPush: () -> Unit): Boolean {
        if (targetDepth <= state.depth || token()) return false
        val marks = state.copyScopeMarks(targetDepth)
        val mark = state.assertionTrail.size
        marks[state.depth] = mark
        for (level in state.depth + 1 until targetDepth) {
            onAdditionalPush()
            if (token.admission?.exhausted == true || token()) return false
            marks[level] = mark
        }
        return commit(snapshot(scopes = marks, sharedPrefixHint = mark), token)
    }

    fun assertBound(
        column: Int,
        upper: Boolean,
        side: ExactLpSide,
        witness: Long,
        token: ExecutionControl = ExecutionControl.Never,
    ): Boolean {
        val before = state.assertionTrail
        if (token.admission?.exhausted == true || token.pollStop() || column !in 0 until state.model.numVars ||
            (column >= state.model.n && !state.rows.row(column - state.model.n).active) || witness < 0L ||
            (witness <= state.assertionWitnessCeiling && containsWitness(before, witness)) ||
            state.boundRevision == Long.MAX_VALUE
        ) {
            return false
        }
        val next = snapshot(
            assertions = before.append(LpBoundAssertion(column, upper, side, witness, state.depth)),
            boundRevision = state.boundRevision + 1L,
            changedColumns = intArrayOf(column),
            sharedPrefixHint = before.size,
        )
        return commit(next, token)
    }

    fun assertBounds(
        assertions: List<LpBoundAssertion>,
        token: ExecutionControl = ExecutionControl.Never,
    ): LpBoundBatchResult {
        if (token()) return LpBoundBatchResult.Declined(0)
        state.conflict?.let { return LpBoundBatchResult.Conflict(0, it) }
        if (assertions.isEmpty()) return LpBoundBatchResult.Applied(0)
        val projectable = state.canProjectWorkingModel(token)
        if (!projectable && token()) return LpBoundBatchResult.Declined(0)
        val before = state.assertionTrail
        val numVars = state.model.numVars
        var witnessCeiling = state.assertionWitnessCeiling
        var witnesses: LongHashSet? = null
        var lower: MutableIntObjectMap<LpBoundAssertion>? = null
        var upper: MutableIntObjectMap<LpBoundAssertion>? = null
        val single = assertions.size == 1
        val changedSeen = if (single) null else IntHashSet(assertions.size)
        val changedList = if (single) null else IntArrayList(assertions.size)
        var count = 0
        var conflict = false
        val stride = PollStride()
        for (assertion in assertions) {
            val pollFailed = if (projectable) {
                (stride.due() && token()) || token.admission?.exhausted == true
            } else {
                token.admission?.exhausted == true || token.pollStop()
            }
            if (pollFailed || assertion.column !in 0 until numVars || assertion.depth != state.depth ||
                (assertion.column >= state.model.n && !state.rows.row(assertion.column - state.model.n).active) ||
                assertion.witness < 0L || state.boundRevision > Long.MAX_VALUE - count - 1L
            ) {
                return LpBoundBatchResult.Declined(count + 1)
            }
            if (witnesses != null || assertion.witness <= witnessCeiling) {
                val seen = witnesses ?: LongHashSet().also { index ->
                    for (i in 0 until before.size) index.add(before[i].witness)
                    for (prior in 0 until count) index.add(assertions[prior].witness)
                    witnesses = index
                }
                if (!seen.add(assertion.witness)) return LpBoundBatchResult.Declined(count + 1)
            } else {
                witnessCeiling = assertion.witness
            }
            val column = assertion.column
            val previousLower = lower?.get(column) ?: state.activeSide(column, false)
            val previousUpper = upper?.get(column) ?: state.activeSide(column, true)
            val previous = if (assertion.upper) previousUpper else previousLower
            val strengthened = previous == null || assertion.side.strongerThan(previous.side, assertion.upper)
            val nextLower = if (!assertion.upper && strengthened) assertion else previousLower
            val nextUpper = if (assertion.upper && strengthened) assertion else previousUpper
            if (strengthened && !single) {
                if (assertion.upper) {
                    val map = upper ?: MutableIntObjectMap<LpBoundAssertion>(
                        initialCapacity = assertions.size.coerceAtMost(16),
                    ).also { upper = it }
                    map.put(column, assertion)
                } else {
                    val map = lower ?: MutableIntObjectMap<LpBoundAssertion>(
                        initialCapacity = assertions.size.coerceAtMost(16),
                    ).also { lower = it }
                    map.put(column, assertion)
                }
            }
            count++
            if (changedSeen != null && changedList != null && changedSeen.add(column)) changedList.add(column)
            if (!ExactLpBounds(nextLower?.side, nextUpper?.side).consistent) {
                conflict = true
                break
            }
        }
        val changedColumns = if (single) {
            intArrayOf(assertions[0].column)
        } else {
            checkNotNull(changedList).toIntArray().also { it.sort() }
        }
        val next = snapshot(
            assertions = before.appendAll(assertions, count),
            boundRevision = state.boundRevision + count,
            changedColumns = changedColumns,
            sharedPrefixHint = before.size,
        )
        if (!commit(next, token)) return LpBoundBatchResult.Declined(count)
        return if (conflict) {
            LpBoundBatchResult.Conflict(count, requireNotNull(state.conflict))
        } else {
            LpBoundBatchResult.Applied(count)
        }
    }

    fun pop(targetDepth: Int, token: ExecutionControl = ExecutionControl.Never): Boolean {
        if (token() || targetDepth !in 0..state.depth) return false
        if (targetDepth == state.depth) return true
        if (state.boundRevision == Long.MAX_VALUE || state.popRevision == Long.MAX_VALUE) return false
        val retained = state.scopeMark(targetDepth)
        val beforeAssertions = state.assertionTrail
        val assertions = beforeAssertions.truncate(retained)
        val beforeRows = state.rows
        val rows = beforeRows.popped(targetDepth)
        val changedRows = if (rows === beforeRows) {
            EMPTY_INT_ARRAY
        } else {
            val list = IntArrayList()
            for (i in 0 until rows.size) if (rows.row(i) != beforeRows.row(i)) list.add(i)
            list.toIntArray()
        }
        if (changedRows.isNotEmpty()) {
            if (state.rowRevision == Long.MAX_VALUE) return false
            val removed = HashSet<Int>()
            for (row in changedRows) if (beforeRows.row(row).active && !rows.row(row).active) removed.add(row)
            if (!canDeactivate(removed, assertions)) return false
        }
        val changedColumns = collectChangedColumns(beforeAssertions, retained, changedRows, state.model.n)
        val next = snapshot(
            assertions = assertions,
            // The same rows object when none go, so the popped state can derive from this one.
            rows = rows,
            rowRevision = state.rowRevision + if (changedRows.isEmpty()) 0L else 1L,
            scopes = state.copyScopeMarks(targetDepth),
            boundRevision = state.boundRevision + 1L,
            popRevision = state.popRevision + 1L,
            changedColumns = changedColumns,
            sharedPrefixHint = if (rows === beforeRows) retained else -1,
        )
        return commit(next, token)
    }

    fun replaceObjective(objective: ExactLpObjective, token: ExecutionControl = ExecutionControl.Never): Boolean {
        if (token() || objective.size != state.model.numVars || state.objectiveRevision == Long.MAX_VALUE) return false
        val pricesInactiveRow = (0 until state.model.m).any {
            !state.rows.row(it).active && !objective.cost(state.model.n + it).value.isZero
        }
        if (pricesInactiveRow) return false
        val next = snapshot(
            baseModel = state.baseModel.withObjective(objective),
            objectiveRevision = state.objectiveRevision + 1L,
            sharedPrefixHint = state.assertionTrail.size,
        )
        return commit(next, token)
    }

    fun resetRoot(token: ExecutionControl = ExecutionControl.Never): Boolean {
        if (token() || state.boundRevision == Long.MAX_VALUE || state.popRevision == Long.MAX_VALUE) return false
        val beforeRows = state.rows
        val rows = beforeRows.popped(0)
        val changedRows = if (rows === beforeRows) {
            EMPTY_INT_ARRAY
        } else {
            val list = IntArrayList()
            for (i in 0 until rows.size) if (rows.row(i) != beforeRows.row(i)) list.add(i)
            list.toIntArray()
        }
        if (changedRows.isNotEmpty() && state.rowRevision == Long.MAX_VALUE) return false
        if (changedRows.isNotEmpty()) {
            val removed = HashSet<Int>()
            for (row in changedRows) if (!rows.row(row).active) removed.add(row)
            if (!canDeactivate(removed, LpAssertionTrail.EMPTY)) return false
        }
        val changedColumns = collectChangedColumns(state.assertionTrail, 0, changedRows, state.model.n)
        return commit(
            snapshot(
                assertions = LpAssertionTrail.EMPTY,
                scopes = EMPTY_INT_ARRAY,
                rows = rows,
                rowRevision = state.rowRevision + if (changedRows.isEmpty()) 0L else 1L,
                boundRevision = state.boundRevision + 1L,
                popRevision = state.popRevision + 1L,
                changedColumns = changedColumns,
                sharedPrefixHint = if (rows === beforeRows) 0 else -1,
            ),
            token,
        )
    }

    fun recenter(origins: List<ExactLpNumber>, token: ExecutionControl = ExecutionControl.Never): Boolean {
        if (token() || origins.size != state.model.n) return false
        if ((0 until state.model.n).all { origins[it] == state.model.column(it).origin }) return true
        val before = state.assertionTrail
        if (state.boundRevision == Long.MAX_VALUE || state.objectiveRevision == Long.MAX_VALUE ||
            before.any { it.side.number.ieeeBits != null || it.side.premises?.hasIeeeInput == true }
        ) {
            return false
        }
        val base = try {
            state.baseModel.recentered(origins)
        } catch (_: IllegalArgumentException) {
            return false
        }
        val assertions = LpAssertionTrail.of(before.map { assertion ->
            if (assertion.column >= state.model.n) return@map assertion
            val delta = origins[assertion.column].value - state.model.column(assertion.column).origin.value
            if (delta.isZero) {
                assertion
            } else {
                assertion.copy(
                    side = assertion.side.copy(number = ExactLpNumber.of(assertion.side.number.value - delta)),
                )
            }
        })
        val changed = IntArrayList()
        for (j in 0 until state.model.n) if (origins[j] != state.model.column(j).origin) changed.add(j)
        val next = snapshot(
            baseModel = base,
            assertions = assertions,
            boundRevision = state.boundRevision + 1L,
            objectiveRevision = state.objectiveRevision + 1L,
            changedColumns = changed.toIntArray(),
        )
        return commit(next, token)
    }

    fun append(row: LpScopedRow, scoped: Boolean, token: ExecutionControl = ExecutionControl.Never): Boolean =
        append(emptyList(), listOf(row), scoped, token)

    fun append(
        columns: List<LpStructuralColumn>,
        rows: List<LpScopedRow>,
        scoped: Boolean,
        token: ExecutionControl = ExecutionControl.Never,
        permanentRows: Set<Long> = emptySet(),
    ): Boolean {
        if (token()) return false
        if (columns.isEmpty() && rows.isEmpty()) return permanentRows.isEmpty()
        val newN = state.model.n.toLong() + columns.size
        val newM = state.model.m.toLong() + rows.size
        if (newN + newM >= Int.MAX_VALUE || !structuralRevisionAvailable() ||
            rows.any { it.id <= state.rows.lastId || !it.validFor(newN.toInt()) } ||
            rows.zipWithNext().any { (left, right) -> left.id >= right.id }
        ) {
            return false
        }
        if (!rows.map { it.id }.containsAll(permanentRows) ||
            rows.any { it.id in permanentRows && (!it.metadata.global || it.metadata.premises != null) }
        ) {
            return false
        }
        val nnz = (0 until state.model.n).sumOf { state.model.columnEntries(it).size.toLong() } +
            rows.sumOf { it.coefficientCount.toLong() }
        if (nnz + newM > Int.MAX_VALUE || token()) return false
        val identities = state.rows.append(rows.map { it.id }, if (scoped) state.depth else null, permanentRows)
        val assertions = if (columns.isEmpty()) {
            state.assertionTrail
        } else {
            LpAssertionTrail.of(state.assertionTrail.map { assertion ->
                if (assertion.column < state.model.n) {
                    assertion
                } else {
                    assertion.copy(column = assertion.column + columns.size)
                }
            })
        }
        return commit(
            snapshot(
                baseModel = state.baseModel.appendScopedRows(columns, rows),
                assertions = assertions,
                rows = identities,
                matrixRevision = state.matrixRevision + 1L,
                boundRevision = state.boundRevision + 1L,
                objectiveRevision = state.objectiveRevision + 1L,
                rowRevision = state.rowRevision + 1L,
            ),
            token,
        )
    }

    fun replaceRows(
        retired: Set<Long>,
        columns: List<LpStructuralColumn>,
        rows: List<LpScopedRow>,
        scoped: Boolean,
        token: ExecutionControl = ExecutionControl.Never,
        permanentRows: Set<Long> = emptySet(),
        objective: ExactLpObjective? = null,
        assertions: List<LpBoundAssertion> = emptyList(),
    ): Boolean {
        val staged = LpBoundTrail(state)
        val hidden = if (retired.isEmpty()) true else if (scoped) staged.suspend(retired, token)
        else staged.deactivate(retired, token)
        if (!hidden || !staged.append(columns, rows, scoped, token, permanentRows) ||
            (objective != null && !staged.replaceObjective(objective, token)) ||
            staged.assertBounds(assertions, token) is LpBoundBatchResult.Declined || token()
        ) {
            return false
        }
        state = staged.state
        return true
    }

    fun deactivate(id: Long, token: ExecutionControl = ExecutionControl.Never): Boolean = deactivate(setOf(id), token)

    fun deactivate(ids: Set<Long>, token: ExecutionControl = ExecutionControl.Never): Boolean {
        if (token()) return false
        val indices = rowIndices(ids) ?: return false
        val changed = indices.filterTo(HashSet()) {
            state.rows.row(it).active || state.rows.row(it).suspendedAt != null
        }
        if (changed.isEmpty()) return true
        if (state.boundRevision == Long.MAX_VALUE || !canDeactivate(changed, state.assertionTrail)) return false
        val changedCols = IntArray(changed.size).also { out ->
            var write = 0
            for (row in changed) out[write++] = state.model.n + row
            out.sort()
        }
        return commit(
            snapshot(
                rows = state.rows.deactivate(changed),
                boundRevision = state.boundRevision + 1L,
                rowRevision = state.rowRevision + 1L,
                changedColumns = changedCols,
            ),
            token,
        )
    }

    fun suspend(ids: Set<Long>, token: ExecutionControl = ExecutionControl.Never): Boolean {
        if (token() || state.depth == 0) return false
        val indices = rowIndices(ids) ?: return false
        val active = indices.filterTo(HashSet()) { state.rows.row(it).active }
        if (active.isEmpty()) return true
        if (state.boundRevision == Long.MAX_VALUE || !canDeactivate(active, state.assertionTrail)) return false
        val changedCols = IntArray(active.size).also { out ->
            var write = 0
            for (row in active) out[write++] = state.model.n + row
            out.sort()
        }
        return commit(
            snapshot(
                rows = state.rows.suspend(active, state.depth),
                boundRevision = state.boundRevision + 1L,
                rowRevision = state.rowRevision + 1L,
                changedColumns = changedCols,
            ),
            token,
        )
    }

    private fun rowIndices(ids: Set<Long>): Set<Int>? {
        if (ids.isEmpty()) return emptySet()
        val indices = HashSet<Int>()
        for (index in 0 until state.rows.size) if (state.rows.row(index).id in ids) indices.add(index)
        return indices.takeIf { it.size == ids.size }
    }

    fun compact(token: ExecutionControl = ExecutionControl.Never): Boolean =
        compact(LpLayoutRemap(state.model.n, state.rows), token)

    fun compact(remap: LpLayoutRemap, token: ExecutionControl = ExecutionControl.Never): Boolean {
        if (token() || !remap.matches(state.model, state.rows)) return false
        if (remap.unchanged) return true
        if (!structuralRevisionAvailable()) return false
        for (column in 0 until state.model.n) {
            if (token()) return false
            if (remap.column(column) < 0 && !canRemoveColumn(column, remap)) return false
        }
        val before = state.assertionTrail
        val assertions = ArrayList<LpBoundAssertion>(before.size)
        val marks = IntArray(before.size + 1)
        for (index in 0 until before.size) {
            val assertion = before[index]
            val column = remap.column(assertion.column)
            if (column >= 0) assertions.add(assertion.copy(column = column))
            marks[index + 1] = assertions.size
        }
        val nextScopes = if (state.depth == 0) {
            EMPTY_INT_ARRAY
        } else {
            IntArray(state.depth) { marks[state.scopeMark(it)] }
        }
        return commit(
            snapshot(
                baseModel = state.baseModel.compactLayout(remap),
                assertions = LpAssertionTrail.of(assertions),
                scopes = nextScopes,
                rows = state.rows.compact(),
                matrixRevision = state.matrixRevision + 1L,
                boundRevision = state.boundRevision + 1L,
                objectiveRevision = state.objectiveRevision + 1L,
                rowRevision = state.rowRevision + 1L,
            ),
            token,
        )
    }

    private fun canRemoveColumn(column: Int, remap: LpLayoutRemap): Boolean {
        val model = state.model
        if (!model.objective.cost(column).value.isZero ||
            model.columnEntries(column).any { remap.row(it.row) >= 0 && !it.number.value.isZero }
        ) {
            return false
        }
        val source = model.column(column)
        if (!source.bounds.consistent) return false
        if (!source.integral) return true
        val lower = source.bounds.lower ?: return true
        val upper = source.bounds.upper ?: return true
        val lo = lower.number.value + source.origin.value
        val hi = upper.number.value + source.origin.value
        var minimum = lo.ceilInteger()
        var maximum = hi.floorInteger()
        if (lower.strict && lo.isInteger) minimum += BIG_ONE
        if (upper.strict && hi.isInteger) maximum -= BIG_ONE
        return minimum <= maximum
    }

    private fun structuralRevisionAvailable(): Boolean =
        state.matrixRevision < Long.MAX_VALUE &&
            state.boundRevision < Long.MAX_VALUE &&
            state.objectiveRevision < Long.MAX_VALUE &&
            state.rowRevision < Long.MAX_VALUE

    private fun canDeactivate(indices: Set<Int>, assertions: List<LpBoundAssertion>): Boolean {
        if (indices.isEmpty()) return true
        if (state.rowRevision == Long.MAX_VALUE) return false
        if (indices.any { !state.model.objective.cost(state.model.n + it).value.isZero }) return false
        return assertions.none { it.column >= state.model.n && it.column - state.model.n in indices }
    }

    private fun snapshot(
        baseModel: ExactLpModel = state.baseModel,
        assertions: LpAssertionTrail = state.assertionTrail,
        scopes: IntArray = state.scopeMarksArray(),
        boundRevision: Long = state.boundRevision,
        objectiveRevision: Long = state.objectiveRevision,
        popRevision: Long = state.popRevision,
        changedColumns: IntArray = EMPTY_INT_ARRAY,
        matrixRevision: Long = state.matrixRevision,
        rows: LpScopedRows = state.rows,
        rowRevision: Long = state.rowRevision,
        sharedPrefixHint: Int = -1,
    ): LpExactState = state.derive(
        baseModel = baseModel,
        assertions = assertions,
        scopes = scopes,
        boundRevision = boundRevision,
        objectiveRevision = objectiveRevision,
        popRevision = popRevision,
        changedColumns = changedColumns,
        matrixRevision = matrixRevision,
        rows = rows,
        rowRevision = rowRevision,
        sharedPrefixHint = sharedPrefixHint,
    )

    private fun commit(next: LpExactState, token: ExecutionControl): Boolean {
        if (token.admission?.exhausted == true || token.pollStop()) return false
        state = next
        return true
    }
}

private fun containsWitness(assertions: LpAssertionTrail, witness: Long): Boolean {
    for (index in 0 until assertions.size) if (assertions[index].witness == witness) return true
    return false
}

private fun collectChangedColumns(
    assertions: LpAssertionTrail,
    from: Int,
    changedRows: IntArray,
    structuralColumns: Int,
): IntArray {
    val droppedCount = assertions.size - from
    val total = droppedCount + changedRows.size
    if (total == 0) return EMPTY_INT_ARRAY
    if (total == 1) {
        val column = if (droppedCount == 1) assertions[from].column else structuralColumns + changedRows[0]
        return intArrayOf(column)
    }
    val seen = IntHashSet(total)
    val columns = IntArrayList(total)
    for (index in from until assertions.size) {
        val column = assertions[index].column
        if (seen.add(column)) columns.add(column)
    }
    for (row in changedRows) {
        val column = structuralColumns + row
        if (seen.add(column)) columns.add(column)
    }
    return columns.toIntArray().also { it.sort() }
}
