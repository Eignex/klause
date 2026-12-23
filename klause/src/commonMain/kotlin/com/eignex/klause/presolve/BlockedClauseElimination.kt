package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntHashSet

internal class BceResult(
    val changed: Boolean,
    val interrupted: Boolean,
)

// Blocked-clause elimination over the pure-SAT part of the model. A clause `C` is blocked on its literal `ℓ`
// when every resolvent of `C` on `var(ℓ)` is a tautology. A blocked clause is satisfiability-redundant;
// if a reduced solution falsifies `C`, setting `ℓ` true repairs it without breaking any clause containing
// `¬ℓ`. The blocking variable must be objective-free and occur only in clean all-Boolean clauses.
// clauses), so the repair affects nothing else. Satisfiability-preserving, not solution-set preserving.
// M. Järvisalo, A. Biere, M. Heule, "Blocked clause elimination", TACAS 2010,
// https://doi.org/10.1007/978-3-642-12002-2_10.
internal object BlockedClauseElimination {

    // Blocked-clause elimination directly on PresolveMatrix + MatrixOccurrenceIndex + MatrixChangeCursor.
    // Tombstones blocked Clause slots over pure-SAT Boolean variables and pushes RebuildStep.RepairClause
    // in reverse elimination order.
    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
    ): BceResult {
        if (matrix.infeasible) return BceResult(changed = false, interrupted = false)
        val nb = matrix.numBoolVars
        if (nb == 0) {
            matrix.syncCursor(cursor)
            return BceResult(changed = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingBoolCols(cursor)
        ) {
            return BceResult(changed = false, interrupted = false)
        }
        if (control()) return BceResult(changed = false, interrupted = true)

        val savedCursor = cursor.copy()
        val scope = matrix.cleanClauseColumns(objectiveBoolVars, BCE_WORK_WEIGHT, control)
        var changed = scope.changed
        if (scope.interrupted) {
            cursor.restoreFrom(savedCursor)
            return BceResult(changed = changed, interrupted = true)
        }

        val removed = ArrayList<Blocked>()
        var interrupted = false
        for (slot in scope.clauseSlots) {
            if (control()) {
                interrupted = true
                break
            }
            val clause = matrix.factorOrNull(slot) as? Clause ?: continue
            val blocking =
                blockingLiteralOnMatrix(matrix, slot, clause.literals, scope.eligible, AttemptWork(control), control)
                    ?: continue
            matrix.tombstone(slot, control)
            if (clause.literals.size == 1) matrix.markBoolEliminated(Lit.variable(blocking))
            removed.add(Blocked(clause.literals, blocking))
            changed = true
        }
        if (removed.isNotEmpty()) {
            matrix.pushRebuild(removed.asRebuilds())
        }
        if (interrupted || control()) {
            cursor.restoreFrom(savedCursor)
            return BceResult(changed = changed, interrupted = true)
        }
        matrix.syncCursor(cursor)
        return BceResult(changed = changed, interrupted = false)
    }

    private fun blockingLiteralOnMatrix(
        matrix: PresolveMatrix,
        selfSlot: Int,
        c: IntArray,
        eligible: BooleanArray,
        work: AttemptWork,
        control: ExecutionControl,
    ): Int? {
        if (!work.visit()) return null
        for (l in c) {
            if (!work.visit()) return null
            if (!eligible[Lit.variable(l)]) continue
            if (blockedOnMatrix(matrix, selfSlot, c, l, work, control)) return l
            if (work.stopped) return null
        }
        return null
    }

    private fun blockedOnMatrix(
        matrix: PresolveMatrix,
        selfSlot: Int,
        c: IntArray,
        l: Int,
        work: AttemptWork,
        control: ExecutionControl,
    ): Boolean {
        val v = Lit.variable(l)
        val negL = Lit.negate(l)
        val slots = matrix.liveBoolSlots(v, control)
        val opposite = ArrayList<IntArray>()
        for (slot in slots) {
            if (slot == selfSlot) continue
            val d = matrix.factorOrNull(slot) as? Clause ?: return false
            val lits = d.literals
            var hasNeg = false
            for (dl in lits) {
                if (dl == negL) {
                    hasNeg = true
                    break
                }
            }
            if (hasNeg) {
                opposite.add(lits)
                if (opposite.size > BCE_OCCURRENCE_CAP) return false
            }
        }
        if (opposite.isEmpty()) return true
        val cLits = IntHashSet()
        for (k in c) {
            if (!work.visit()) return false
            if (Lit.variable(k) != v) cLits.add(k)
        }
        for (i in opposite.indices) {
            if (!work.visit()) return false
            if (!clashesElsewhere(cLits, opposite[i], v, work)) return false
        }
        return true
    }

    private fun clashesElsewhere(cLits: IntHashSet, d: IntArray, v: Int, work: AttemptWork): Boolean {
        for (dl in d) {
            if (!work.visit()) return false
            if (Lit.variable(dl) == v) continue
            if (Lit.negate(dl) in cLits) return true
        }
        return false
    }

    private class AttemptWork(private val cancellation: ExecutionControl) {
        private var visits = 0
        var stopped = false
            private set

        fun visit(): Boolean {
            if (stopped) return false
            if (visits >= BCE_ATTEMPT_VISIT_CAP) {
                stopped = true
                cancellation.presolveBudget()?.activeInvocation?.interrupted = true
                return false
            }
            visits++
            cancellation.charge(BCE_WORK_WEIGHT)
            stopped = cancellation()
            return !stopped
        }
    }

    private class Blocked(val clause: IntArray, val blockingLit: Int)

    // Latest first: each repair forces the blocking literal of a clause the assignment leaves unsatisfied.
    private fun List<Blocked>.asRebuilds(): SourceRebuilds =
        SourceRebuilds(asReversed().map { RebuildStep.RepairClause(it.clause, it.blockingLit) })
}
