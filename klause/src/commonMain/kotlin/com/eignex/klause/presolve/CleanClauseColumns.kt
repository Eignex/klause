package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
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
    internal val stop = MatrixChangeCursor()
    private var objectiveBoolVars: Set<Int> = emptySet()
    private var numBoolVars: Int = -1
    internal var slotCount: Int = -1
    private var initialized: Boolean = false

    internal var eligible: BooleanArray = BooleanArray(0)
    internal val clauseSlots = IntArrayList()
    internal var clauseSlotsArray: IntArray = EMPTY_SLOTS

    internal var nextSlot: Int = 0
    internal var nextPinVar: Int = 0
    internal var nextPinOccIdx: Int = 0
    internal var pinOccListSize: Int = 0
    internal var done: Boolean = false

    val hasPending: Boolean get() = initialized && !done

    fun matches(matrix: PresolveMatrix, protectedBools: Set<Int>): Boolean =
        initialized &&
            numBoolVars == matrix.numBoolVars &&
            objectiveBoolVars == protectedBools &&
            matrix.changeLog.unchangedSince(stop, bools = true)

    fun resetFor(matrix: PresolveMatrix, protectedBools: Set<Int>) {
        val nb = matrix.numBoolVars
        numBoolVars = nb
        slotCount = matrix.slotCount
        objectiveBoolVars = if (protectedBools.isEmpty()) emptySet() else protectedBools.toSet()
        eligible = BooleanArray(nb) { v -> v !in objectiveBoolVars && matrix.occurrences.boolDegree(v) > 0 }
        clauseSlots.clear()
        clauseSlotsArray = EMPTY_SLOTS
        nextSlot = 0
        nextPinVar = 0
        nextPinOccIdx = 0
        pinOccListSize = 0
        done = false
        initialized = true
        matrix.syncCursor(stop)
    }

    fun finish(matrix: PresolveMatrix) {
        clauseSlotsArray = clauseSlots.toIntArray()
        done = true
        matrix.syncCursor(stop)
    }

    fun acknowledgeOwnEdits(matrix: PresolveMatrix) {
        if (done) matrix.syncCursor(stop)
    }

    fun markIneligible(v: Int) {
        if (v in eligible.indices) eligible[v] = false
    }

    fun clear() {
        stop.reset()
        objectiveBoolVars = emptySet()
        numBoolVars = -1
        slotCount = -1
        initialized = false
        eligible = BooleanArray(0)
        clauseSlots.clear()
        clauseSlotsArray = EMPTY_SLOTS
        nextSlot = 0
        nextPinVar = 0
        nextPinOccIdx = 0
        pinOccListSize = 0
        done = false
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
    if (state.matches(this, objectiveBoolVars)) {
        if (state.done) {
            return CleanClauseColumns(state.eligible, state.clauseSlotsArray, changed = false, interrupted = false)
        }
    } else {
        state.resetFor(this, objectiveBoolVars)
    }

    val nb = numBoolVars
    val eligible = state.eligible
    var changed = false
    var processed = 0
    while (state.nextSlot < state.slotCount) {
        val slot = state.nextSlot
        control.charge(workWeight)
        if (isLive(slot) && visitClauseScopeSlot(slot, nb, eligible, state.clauseSlots, control)) {
            changed = true
        }
        state.nextSlot = slot + 1
        processed++
        val pollDue = (processed and CLAUSE_SCAN_POLL_MASK) == 0 || control.accounting != null
        if (pollDue && control()) {
            syncCursor(state.stop)
            return CleanClauseColumns(eligible, CleanClauseScanState.EMPTY_SLOTS, changed, interrupted = true)
        }
    }
    if (processed > 0 && control()) {
        syncCursor(state.stop)
        return CleanClauseColumns(eligible, CleanClauseScanState.EMPTY_SLOTS, changed, interrupted = true)
    }

    if (!verifyPinnedUnitClauses(nb, eligible, state, control)) {
        syncCursor(state.stop)
        return CleanClauseColumns(eligible, CleanClauseScanState.EMPTY_SLOTS, changed, interrupted = true)
    }
    state.finish(this)
    if (control()) {
        return CleanClauseColumns(eligible, CleanClauseScanState.EMPTY_SLOTS, changed, interrupted = true)
    }
    return CleanClauseColumns(eligible, state.clauseSlotsArray, changed, interrupted = false)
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

private fun PresolveMatrix.verifyPinnedUnitClauses(
    nb: Int,
    eligible: BooleanArray,
    state: CleanClauseScanState,
    control: ExecutionControl,
): Boolean {
    var processed = 0
    while (state.nextPinVar < nb) {
        val v = state.nextPinVar
        if (!eligible[v]) {
            state.nextPinVar = v + 1
            state.nextPinOccIdx = 0
            continue
        }
        val pin = columns.boolValueOrNull(v)
        if (pin == null) {
            state.nextPinVar = v + 1
            state.nextPinOccIdx = 0
            continue
        }
        val expectedLit = Lit.make(v, pin)
        val raw = occurrences.rawBoolSlotList(v)
        val list = if (state.nextPinOccIdx > 0 && raw != null && raw.size == state.pinOccListSize) {
            raw
        } else {
            state.nextPinOccIdx = 0
            val prepared = occurrences.prepareBoolSlotList(v, this)
            state.pinOccListSize = prepared?.size ?: 0
            if (prepared != null) control.charge(1L)
            prepared
        }
        var hasUnit = false
        if (list != null) {
            while (state.nextPinOccIdx < list.size) {
                control.charge(1L)
                val s = list[state.nextPinOccIdx++]
                if (isLive(s)) {
                    val c = factorOrNull(s) as? Clause
                    if (c != null && c.literals.size == 1 && c.literals[0] == expectedLit) {
                        hasUnit = true
                        break
                    }
                }
                processed++
                val pollDue = (processed and CLAUSE_SCAN_POLL_MASK) == 0 || control.accounting != null
                if (pollDue && control()) return false
            }
        }
        if (!hasUnit) eligible[v] = false
        state.nextPinVar = v + 1
        state.nextPinOccIdx = 0
        if (control.accounting != null && control()) return false
    }
    return true
}

// Meters clause elimination and polls its stop every `CLAUSE_SCAN_POLL_MASK + 1` visits. With `pollEveryMeteredVisit`
// a metered control is polled at each visit, so a pass overspends its slice by at most one visit.
internal class ClauseWork(
    private val control: ExecutionControl,
    private val pollEveryMeteredVisit: Boolean,
    private val privateBudget: PresolveBudget? = null,
) {
    private var visits = 0
    var stopped = false
        private set

    fun visit(): Boolean {
        if (stopped) return false
        visits++
        // A fork owns its whole local quota. Check it at every visit, but walk the containing
        // cancellation chain only at scan checkpoints and between candidates.
        if (privateBudget != null) {
            privateBudget.charge(DEFAULT_PASS_WORK_WEIGHT)
            stopped = privateBudget.remaining() == 0L || ((visits and CLAUSE_SCAN_POLL_MASK) == 0 && control())
            return !stopped
        }
        control.charge(DEFAULT_PASS_WORK_WEIGHT)
        val due = (visits and CLAUSE_SCAN_POLL_MASK) == 0 || (pollEveryMeteredVisit && control.accounting != null)
        if (due && control()) stopped = true
        return !stopped
    }
}
