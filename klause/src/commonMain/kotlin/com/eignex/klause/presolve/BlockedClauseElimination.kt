package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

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
        fun visit(team: PresolveTeam?): Boolean {
            val checks = team?.let { BatchChecks(matrix, scope.eligible, sweep, it, control) }
            var position = sweep.resumeAt
            // Give an interrupted candidate the full slice on retry, even if it exceeds a worker's share.
            var retry = resume.hasPending
            return sweep.visitAll { slot ->
                if (control()) return@visitAll false
                val index = position++
                if (position == sweep.order.size) position = 0
                val clause = matrix.factorOrNull(slot) as? Clause ?: return@visitAll true
                val candidate = if (retry) null else checks?.lookup(index, clause.literals)
                retry = false
                if (checks != null && control()) return@visitAll false
                val blocking = candidate ?: blockingLiteralOnMatrix(matrix, clause.literals, scope.eligible, work) {
                    blockedOnMatrix(matrix, slot, clause.literals, it, marks, work, control)
                }
                if (work.stopped) return@visitAll false
                if (blocking != Lit.NONE) {
                    matrix.tombstone(slot, control)
                    if (clause.literals.size == 1) matrix.markBoolEliminated(Lit.variable(blocking))
                    removed.add(Blocked(clause.literals, blocking))
                    checks?.deleted(clause.literals)
                    sweep.markChanged()
                }
                true
            }
        }
        val parallelism = control.presolveBudget()?.parallelism
        val completed = try {
            if (parallelism != null && parallelism.width > 1 && sweep.order.size >= 2 * BCE_CLAUSES_PER_LANE) {
                parallelism.run(sweep.order.size / BCE_CLAUSES_PER_LANE) { visit(it) }
            } else {
                visit(null)
            }
        } finally {
            if (removed.isNotEmpty()) matrix.pushRebuild(removed.asRebuilds())
        }
        val result = resume.end(matrix, cursor, sweep, completed && !control())
        if (result.interrupted) resume.columns.acknowledgeOwnEdits(matrix)
        return result
    }

    private class BatchChecks(
        private val matrix: PresolveMatrix,
        private val eligible: BooleanArray,
        private val sweep: CandidateSweep,
        private val team: PresolveTeam,
        private val control: ExecutionControl,
    ) {
        private val deletedLiterals = IntHashSet()
        private var start = 0
        private var end = 0
        private var answers = emptyList<IntArrayList>()

        // A missing answer requests a serial check, including when a worker ran out of its private share.
        fun lookup(index: Int, literals: IntArray): Int? {
            if (index < start || index >= end) {
                val limit = if (index < sweep.resumeAt) sweep.resumeAt else sweep.order.size
                val lanes = minOf(team.width, (limit - index) / BCE_CLAUSES_PER_LANE)
                // Near the end of a slice, spend the remaining grant in sweep order.
                val available = control.admission?.quotaAvailable ?: return null
                if (end != 0 && available < lanes.toLong() * BCE_CLAUSES_PER_LANE * 1024L) return null
                if (lanes < 2) return null
                start = index
                end = start + lanes * BCE_CLAUSES_PER_LANE
                deletedLiterals.clear()
                answers = team.map(lanes, control) { lane, local ->
                    val first = index + lane * BCE_CLAUSES_PER_LANE
                    val results = IntArrayList(BCE_CLAUSES_PER_LANE)
                    val work = ClauseWork(local, pollEveryMeteredVisit = false, privateBudget = local.presolveBudget())
                    // Private sparse marks grow with clause width, not the model's variable count per lane.
                    val marks = IntHashSet()
                    for (i in first until first + BCE_CLAUSES_PER_LANE) {
                        if (local()) break
                        val clause = matrix.factorOrNull(sweep.order[i]) as? Clause
                        val blocking = if (clause == null) Lit.NONE else {
                            blockingLiteralOnMatrix(matrix, clause.literals, eligible, work) {
                                blockedOnSnapshot(matrix, clause.literals, it, marks, work, local)
                            }
                        }
                        if (work.stopped) break
                        results.add(blocking)
                    }
                    results
                }
            }
            val offset = index - start
            val lane = answers[offset / BCE_CLAUSES_PER_LANE]
            val within = offset % BCE_CLAUSES_PER_LANE
            if (within >= lane.size) return null
            val answer = lane[within]
            // Deletions can only remove resolvents. A positive witness stays valid, but deleting an
            // opposite literal may remove the last non-tautological resolvent of a previously failed check.
            if (answer == Lit.NONE && !deletedLiterals.isEmpty()) {
                if (literals.any { Lit.negate(it) in deletedLiterals }) return null
            }
            return answer
        }

        fun deleted(literals: IntArray) {
            for (lit in literals) deletedLiterals.add(lit)
        }
    }

    private inline fun blockingLiteralOnMatrix(
        matrix: PresolveMatrix,
        c: IntArray,
        eligible: BooleanArray,
        work: ClauseWork,
        blocked: (Int) -> Boolean,
    ): Int {
        if (!work.visit()) return Lit.NONE
        val eligibleLits = IntArrayList()
        for (l in c) {
            if (!work.visit()) return Lit.NONE
            if (eligible[Lit.variable(l)]) eligibleLits.add(l)
        }
        if (eligibleLits.isEmpty()) return Lit.NONE
        val occ = matrix.occurrences
        // Test lowest-degree eligible literals first so pure and low-occurrence blocking literals fire cheaply.
        val order = if (eligibleLits.size <= 1) {
            IntArray(eligibleLits.size) { it }
        } else {
            argsortBy(eligibleLits.size) { a, b ->
                val cmp = occ.boolDegree(Lit.variable(eligibleLits[a]))
                    .compareTo(occ.boolDegree(Lit.variable(eligibleLits[b])))
                if (cmp != 0) cmp else a.compareTo(b)
            }
        }
        for (idx in order) {
            if (!work.visit()) return Lit.NONE
            val l = eligibleLits[idx]
            if (blocked(l)) return l
            if (work.stopped) return Lit.NONE
        }
        return Lit.NONE
    }

    private fun blockedOnSnapshot(
        matrix: PresolveMatrix,
        c: IntArray,
        l: Int,
        marks: IntHashSet,
        work: ClauseWork,
        control: ExecutionControl,
    ): Boolean {
        val v = Lit.variable(l)
        val opposite = Lit.negate(l)
        var marked = false
        control.charge(1L)
        // Read without compacting the shared index. Duplicate and stale slots are harmless.
        val slots = matrix.occurrences.rawBoolSlotList(v) ?: return true
        val degree = matrix.occurrences.boolDegree(v)
        candidates@ for (i in 0 until slots.size) {
            val slot = slots[i]
            control.charge(1L)
            if (!work.visit()) return false
            val d = matrix.factorOrNull(slot) as? Clause ?: continue@candidates
            if (opposite !in d.literals) continue@candidates
            if (!marked) {
                marks.clear()
                for (k in c) {
                    if (!work.visit()) return false
                    if (Lit.variable(k) != v) marks.add(k)
                }
                marked = true
            }
            if (!work.visit()) return false
            for (dl in d.literals) {
                if (!work.visit()) return false
                if (Lit.negate(dl) in marks) continue@candidates
            }
            // The serial kernel collects every live peer before testing resolvents. Preserve that
            // logical scan cost even when a snapshot finds a counterexample early.
            val rest = degree - i - 1
            if (rest > 0) {
                val charge = rest * (1L + DEFAULT_PASS_WORK_WEIGHT)
                control.charge(minOf(charge, checkNotNull(control.presolveBudget()).remaining()))
            }
            return false
        }
        return true
    }

    private fun blockedOnMatrix(
        matrix: PresolveMatrix,
        selfSlot: Int,
        c: IntArray,
        l: Int,
        marks: GenerationMarks,
        work: ClauseWork,
        control: ExecutionControl,
    ): Boolean {
        val v = Lit.variable(l)
        val negL = Lit.negate(l)
        val slots = matrix.liveBoolSlots(v, control)
        val opposite = ArrayList<IntArray>()
        for (slot in slots) {
            if (!work.visit()) return false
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
