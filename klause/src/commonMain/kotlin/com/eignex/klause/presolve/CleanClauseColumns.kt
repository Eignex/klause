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
    fun result(interrupted: Boolean) =
        CleanClauseColumns(eligible, clauseSlots.toIntArray(), changed, interrupted)

    for (slot in 0 until slotCount) {
        control.charge(workWeight)
        if ((slot and CLAUSE_SCAN_POLL_MASK) == 0 && control()) return result(interrupted = true)
        if (!isLive(slot)) continue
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
            continue
        }
        val factor = factorOrNull(slot) ?: continue
        if (factor !is Clause || factor.literals.any { Lit.variable(it) >= nb }) {
            for (v in factor.boolVars) if (v in 0 until nb) eligible[v] = false
        } else if (factor.tautological) {
            tombstone(slot, control)
            changed = true
        } else {
            clauseSlots.add(slot)
        }
    }
    if (control()) return result(interrupted = true)

    for (v in 0 until nb) {
        if (!eligible[v]) continue
        val pin = columns.boolValueOrNull(v) ?: continue
        val expectedLit = Lit.make(v, pin)
        var hasUnit = false
        occurrences.forEachBoolSlot(v, this, control) { s ->
            val c = factorOrNull(s) as? Clause
            hasUnit = c != null && c.literals.size == 1 && c.literals[0] == expectedLit
            !hasUnit
        }
        if (!hasUnit) eligible[v] = false
    }
    return result(interrupted = false)
}

// Meters clause elimination and polls its stop every `CLAUSE_SCAN_POLL_MASK + 1` visits. With `pollEveryMeteredVisit`
// a metered control is polled at each visit, so a pass overspends its slice by at most one visit.
internal class ClauseWork(private val control: ExecutionControl, private val pollEveryMeteredVisit: Boolean) {
    private var visits = 0
    var stopped = false
        private set

    fun visit(): Boolean {
        if (stopped) return false
        visits++
        control.charge(DEFAULT_PASS_WORK_WEIGHT)
        val due = (visits and CLAUSE_SCAN_POLL_MASK) == 0 || (pollEveryMeteredVisit && control.accounting != null)
        if (due && control()) stopped = true
        return !stopped
    }
}
