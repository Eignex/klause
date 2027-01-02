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

internal fun PresolveMatrix.cleanClauseColumns(
    objectiveBoolVars: Set<Int>,
    workWeight: Long,
    control: ExecutionControl,
): CleanClauseColumns {
    val nb = numBoolVars
    val eligible = BooleanArray(nb) { v -> v !in objectiveBoolVars && occurrences.boolDegree(v) > 0 }
    val clauseSlots = IntArrayList()
    var changed = false
    var processed = 0
    for (slot in 0 until slotCount) {
        control.charge(workWeight)
        if (isLive(slot) && visitClauseScopeSlot(slot, nb, eligible, clauseSlots, control)) {
            changed = true
        }
        processed++
        val pollDue = (processed and CLAUSE_SCAN_POLL_MASK) == 0 || control.accounting != null
        if (pollDue && control()) {
            return CleanClauseColumns(BooleanArray(0), EMPTY_CLAUSE_SLOTS, changed, interrupted = true)
        }
    }
    if ((processed > 0 && control()) || !verifyPinnedUnitClauses(nb, eligible, control)) {
        return CleanClauseColumns(BooleanArray(0), EMPTY_CLAUSE_SLOTS, changed, interrupted = true)
    }
    return CleanClauseColumns(eligible, clauseSlots.toIntArray(), changed, interrupted = false)
}

private val EMPTY_CLAUSE_SLOTS = IntArray(0)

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
    control: ExecutionControl,
): Boolean {
    var processed = 0
    for (v in 0 until nb) {
        if (!eligible[v]) continue
        val pin = columns.boolValueOrNull(v) ?: continue
        val expectedLit = Lit.make(v, pin)
        val list = occurrences.prepareBoolSlotList(v, this)
        if (list != null) control.charge(1L)
        var hasUnit = false
        if (list != null) {
            for (i in 0 until list.size) {
                control.charge(1L)
                val s = list[i]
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
        if (control.accounting != null && control()) return false
    }
    return true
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
