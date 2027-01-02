package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor
import com.eignex.util.collections.IntArrayList

// The Booleans clause elimination may remove: objective-free, occurring only in clean all-Boolean clauses, and not
// pinned without a covering unit clause. Collecting them tombstones every tautological clean clause.
internal class CleanClauseColumns(
    val eligible: BooleanArray,
    val clauseSlots: IntArray,
    val changed: Boolean,
    val interrupted: Boolean,
)

// Resumable eligibility scan shared by blocked-clause elimination and bounded variable elimination.
internal class CleanClauseScanState {
    private val work = ResumablePassWork<Pair<BooleanArray, IntArray>>()
    private var objectiveBoolVars: Set<Int> = emptySet()
    private var cachedEligible: BooleanArray = BooleanArray(0)
    private var cachedClauseSlots: IntArray = EMPTY_SLOTS
    private var done: Boolean = false
    internal var sliceChanged: Boolean = false

    val hasPending: Boolean get() = work.hasPending

    fun matches(matrix: PresolveMatrix, protectedBools: Set<Int>): Boolean =
        objectiveBoolVars == protectedBools && work.unchangedSinceStop(matrix, bools = true)

    fun cachedIfReady(matrix: PresolveMatrix, protectedBools: Set<Int>): CleanClauseColumns? =
        if (done && matches(matrix, protectedBools)) {
            CleanClauseColumns(cachedEligible, cachedClauseSlots, changed = false, interrupted = false)
        } else null

    fun advance(
        matrix: PresolveMatrix,
        protectedBools: Set<Int>,
        control: ExecutionControl,
        operation: suspend WorkCursor<Pair<BooleanArray, IntArray>>.(
            () -> ExecutionControl,
        ) -> Pair<BooleanArray, IntArray>,
    ): Pair<BooleanArray, IntArray>? {
        if (!matches(matrix, protectedBools)) {
            clear()
            objectiveBoolVars = if (protectedBools.isEmpty()) emptySet() else protectedBools.toSet()
        }
        sliceChanged = false
        val result = work.advance(matrix, control, bools = true, operation = operation) ?: return null
        cachedEligible = result.first
        cachedClauseSlots = result.second
        done = true
        return result
    }

    fun acknowledgeOwnEdits(matrix: PresolveMatrix) {
        if (done) work.sync(matrix)
    }

    fun markIneligible(v: Int) {
        if (v in cachedEligible.indices) cachedEligible[v] = false
    }

    fun clear() {
        work.clear()
        objectiveBoolVars = emptySet()
        cachedEligible = BooleanArray(0)
        cachedClauseSlots = EMPTY_SLOTS
        done = false
        sliceChanged = false
    }

    companion object {
        internal val EMPTY_SLOTS = IntArray(0)
    }
}

// Sweep resume state carrying the persistent clean-clause eligibility scan across short grants.
internal open class ClauseSweepResume : SweepResume() {
    val columns = CleanClauseScanState()

    override val hasPending: Boolean
        get() = super.hasPending || columns.hasPending

    override fun clear() {
        super.clear()
        columns.clear()
    }
}

internal fun PresolveMatrix.cleanClauseColumns(
    objectiveBoolVars: Set<Int>,
    workWeight: Long,
    control: ExecutionControl,
    state: CleanClauseScanState = CleanClauseScanState(),
): CleanClauseColumns {
    state.cachedIfReady(this, objectiveBoolVars)?.let { return it }
    val result = state.advance(this, objectiveBoolVars, control) { currentControl ->
        val nb = numBoolVars
        val eligible = BooleanArray(nb) { v -> v !in objectiveBoolVars && occurrences.boolDegree(v) > 0 }
        val clauseSlots = IntArrayList()
        var processed = 0
        for (slot in 0 until slotCount) {
            val active = currentControl()
            active.charge(workWeight)
            if (isLive(slot) && visitClauseScopeSlot(slot, nb, eligible, clauseSlots, active)) {
                state.sliceChanged = true
            }
            processed++
            val pollDue = (processed and CLAUSE_SCAN_POLL_MASK) == 0 || active.accounting != null
            if (pollDue && active()) {
                processed = 0
                pauseAt(0L)
            }
        }
        if (processed > 0 && currentControl()()) pauseAt(0L)
        verifyPinnedUnitClauses(this@cleanClauseColumns, nb, eligible, currentControl)
        eligible to clauseSlots.toIntArray()
    }
    if (result == null || control()) {
        return CleanClauseColumns(
            BooleanArray(0),
            CleanClauseScanState.EMPTY_SLOTS,
            state.sliceChanged,
            interrupted = true,
        )
    }
    return CleanClauseColumns(result.first, result.second, state.sliceChanged, interrupted = false)
}

private fun PresolveMatrix.visitClauseScopeSlot(
    slot: Int,
    nb: Int,
    eligible: BooleanArray,
    clauseSlots: IntArrayList,
    control: ExecutionControl,
): Boolean {
    val row = rowOrNull(slot)
    if (row != null) {
        if (row.activator != LinearRow.ALWAYS && row.activator < nb) eligible[row.activator] = false
        if (row.hasBools) {
            for (k in 0 until row.size) {
                val ref = row.refs[k]
                if (Term.isBool(ref)) {
                    val v = Lit.variable(Term.lit(ref))
                    if (v < nb) eligible[v] = false
                }
            }
        }
        return false
    }
    val factor = factorOrNull(slot) ?: return false
    if (factor !is Clause || factor.literals.any { Lit.variable(it) >= nb }) {
        for (v in factor.boolVars) if (v in 0 until nb) eligible[v] = false
        return false
    }
    if (factor.tautological) {
        tombstone(slot, control)
        return true
    }
    clauseSlots.add(slot)
    return false
}

private suspend fun WorkCursor<*>.verifyPinnedUnitClauses(
    matrix: PresolveMatrix,
    nb: Int,
    eligible: BooleanArray,
    currentControl: () -> ExecutionControl,
) {
    var processed = 0
    for (v in 0 until nb) {
        if (!eligible[v]) continue
        val pin = matrix.columns.boolValueOrNull(v) ?: continue
        val expectedLit = Lit.make(v, pin)
        val list = matrix.occurrences.prepareBoolSlotList(v, matrix)
        if (list != null) currentControl().charge(1L)
        var hasUnit = false
        if (list != null) {
            for (i in 0 until list.size) {
                val active = currentControl()
                active.charge(1L)
                val s = list[i]
                if (matrix.isLive(s)) {
                    val c = matrix.factorOrNull(s) as? Clause
                    if (c != null && c.literals.size == 1 && c.literals[0] == expectedLit) {
                        hasUnit = true
                        break
                    }
                }
                processed++
                val pollDue = (processed and CLAUSE_SCAN_POLL_MASK) == 0 || active.accounting != null
                if (pollDue && active()) {
                    processed = 0
                    pauseAt(0L)
                }
            }
        }
        if (!hasUnit) eligible[v] = false
        val active = currentControl()
        if (active.accounting != null && active()) {
            processed = 0
            pauseAt(0L)
        }
    }
}

// BCE checks its slice after every charge. Only a worker with bounded polling may defer a live
// deadline check, and only until the next checkpoint or the publication of a repair.
internal class ClauseWork(private val control: ExecutionControl, pollEveryMeteredVisit: Boolean) {
    private val metered = pollEveryMeteredVisit && control.accounting != null
    private val scan = if (metered && control.stopPolling != null && !control.workScheduled &&
        control.admission?.quotaOwner is PresolveBudget
    ) PresolveScan(control) else null
    private val meter = scan ?: control
    private var visits = 0
    var stopped = false
        private set

    fun visit(): Boolean {
        if (stopped) return false
        visits++
        meter.charge(DEFAULT_PASS_WORK_WEIGHT)
        if (metered || (visits and CLAUSE_SCAN_POLL_MASK) == 0) stopped = scan?.poll() ?: control()
        return !stopped
    }

    fun canCommit(): Boolean {
        if (scan != null) stopped = scan.isCancelled()
        return !stopped
    }
}
