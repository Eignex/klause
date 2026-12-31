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

    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
        resume: ClauseSweepResume = ClauseSweepResume(),
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult.UNCHANGED
        return resume.eliminate(
            matrix, cursor, objectiveBoolVars, control, { it.clauseSlots },
        ) { sweep, eligible, marks, removed ->
            val work = ClauseWork(control, pollEveryMeteredVisit = true)
            val batch = MatrixReadBatch(matrix)
            sweep.visitRanges { start, end ->
                batch.scan<RebuildStep.RepairClause>(
                    start, end, slotAt = { sweep.order[it] },
                    canStart = { !control() },
                    stopped = { work.stopped },
                    analyze = { slot ->
                        val literals = clauseLiterals(slot) ?: return@scan null
                        // The coordinator prepares only postings actually requested, in literal order.
                        val blocking = blockingLiteral(slot, literals, eligible, marks, work) { variable ->
                            matrix.liveBoolSlots(variable, control)
                        }
                        if (blocking != null && work.canCommit()) RebuildStep.RepairClause(literals, blocking) else null
                    },
                    commit = { slot, blocked ->
                        matrix.tombstone(slot, control)
                        if (blocked.clause.size == 1) matrix.markBoolEliminated(Lit.variable(blocked.literal))
                        removed.add(blocked)
                        sweep.markChanged()
                    },
                )
            }
        }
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
            if (negL in lits) opposite.add(lits)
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
}
