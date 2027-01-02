package com.eignex.klause.presolve

import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList

// Blocked-clause elimination over the pure-SAT part of the model. A clause `C` is blocked on its literal `ℓ`
// when every resolvent of `C` on `var(ℓ)` is a tautology. A blocked clause is satisfiability-redundant;
// if a reduced solution falsifies `C`, setting `ℓ` true repairs it without breaking any clause containing
// `¬ℓ`. The blocking variable must be objective-free and occur only in clean all-Boolean clauses,
// so the repair affects nothing else. Satisfiability-preserving, not solution-set preserving.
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
        resume: ClauseSweepResume = ClauseSweepResume(),
        isFinite: Boolean = false,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult.UNCHANGED
        matrix.resultWithoutPass(
            cursor, control, empty = matrix.numBoolVars == 0, bools = true, resuming = resume.hasPending,
        )?.let { return it }

        val scope = matrix.cleanClauseColumns(objectiveBoolVars, DEFAULT_PASS_WORK_WEIGHT, control, resume.columns)
        if (scope.interrupted) return MatrixPassResult(changed = scope.changed, interrupted = true)
        val sweep = resume.begin(matrix, bools = true) { scope.clauseSlots }
        if (scope.changed) sweep.markChanged()

        val removed = ArrayList<Blocked>()
        val marks = GenerationMarks(2 * matrix.numBoolVars)
        val work = ClauseWork(control, pollEveryMeteredVisit = true)
        val batch = MatrixReadBatch(matrix)
        val completed = sweep.visitRanges { start, end ->
            batch.scan<Blocked>(
                start, end, slotAt = { sweep.order[it] },
                canStart = { !control() },
                stopped = { work.stopped },
                analyze = { slot ->
                    val literals = clauseLiterals(slot) ?: return@scan null
                    // Keep unit fixings visible to finite search and propagation.
                    if (isFinite && literals.size == 1) return@scan null
                    // The coordinator prepares only postings actually requested, in literal order.
                    val blocking = blockingLiteral(slot, literals, scope.eligible, marks, work) { variable ->
                        matrix.liveBoolSlots(variable, control)
                    }
                    if (blocking != null && work.canCommit()) Blocked(literals, blocking) else null
                },
                commit = { slot, blocked ->
                    matrix.tombstone(slot, control)
                    if (blocked.clause.size == 1) matrix.markBoolEliminated(Lit.variable(blocked.blockingLit))
                    removed.add(blocked)
                    sweep.markChanged()
                },
            )
        }
        if (removed.isNotEmpty()) matrix.pushRebuild(removed.asRebuilds())
        val result = resume.end(matrix, cursor, sweep, completed && !control())
        if (result.interrupted) resume.columns.acknowledgeOwnEdits(matrix)
        return result
    }

    private inline fun MatrixReadBatch.blockingLiteral(
        selfSlot: Int,
        c: IntArray,
        eligible: BooleanArray,
        marks: GenerationMarks,
        work: ClauseWork,
        postings: (Int) -> IntArray,
    ): Int? {
        if (!work.visit()) return null
        val eligibleLits = IntArrayList()
        for (l in c) {
            if (!work.visit()) return null
            if (eligible[Lit.variable(l)]) eligibleLits.add(l)
        }
        if (eligibleLits.isEmpty()) return null
        // Test lowest-degree eligible literals first so pure and low-occurrence blocking literals fire cheaply.
        val order = if (eligibleLits.size <= 1) {
            IntArray(eligibleLits.size) { it }
        } else {
            argsortBy(eligibleLits.size) { a, b ->
                val cmp = boolDegree(Lit.variable(eligibleLits[a]))
                    .compareTo(boolDegree(Lit.variable(eligibleLits[b])))
                if (cmp != 0) cmp else a.compareTo(b)
            }
        }
        for (idx in order) {
            if (!work.visit()) return null
            val l = eligibleLits[idx]
            if (blockedOn(selfSlot, c, l, marks, work, postings(Lit.variable(l)))) return l
            if (work.stopped) return null
        }
        return null
    }

    private fun MatrixReadBatch.blockedOn(
        selfSlot: Int,
        c: IntArray,
        l: Int,
        marks: GenerationMarks,
        work: ClauseWork,
        slots: IntArray,
    ): Boolean {
        val v = Lit.variable(l)
        val negL = Lit.negate(l)
        val opposite = ArrayList<IntArray>()
        for (slot in slots) {
            if (!work.visit()) return false
            if (slot == selfSlot) continue
            val lits = clauseLiterals(slot) ?: return false
            var hasNeg = false
            for (dl in lits) {
                if (dl == negL) {
                    hasNeg = true
                    break
                }
            }
            if (hasNeg) opposite.add(lits)
        }
        if (opposite.isEmpty()) return true
        marks.clear()
        for (k in c) {
            if (!work.visit()) return false
            if (Lit.variable(k) != v) marks.add(k)
        }
        for (i in opposite.indices) {
            if (!work.visit()) return false
            if (!clashesElsewhere(marks, opposite[i], v, work)) return false
        }
        return true
    }

    private fun clashesElsewhere(
        marks: GenerationMarks,
        d: IntArray,
        v: Int,
        work: ClauseWork,
    ): Boolean {
        for (dl in d) {
            if (!work.visit()) return false
            if (Lit.variable(dl) == v) continue
            if (Lit.negate(dl) in marks) return true
        }
        return false
    }

    private class Blocked(val clause: IntArray, val blockingLit: Int)

    // Latest first: each repair forces the blocking literal of a clause the assignment leaves unsatisfied.
    private fun List<Blocked>.asRebuilds(): SourceRebuilds =
        SourceRebuilds(asReversed().map { RebuildStep.RepairClause(it.clause, it.blockingLit) })
}
