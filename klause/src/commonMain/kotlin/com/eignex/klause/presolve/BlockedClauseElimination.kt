package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList

// Resumable clause sequence retained across interrupted BCE rounds on one PresolveMatrix.
internal class BceResumeState {
    var pendingSlots: IntArray? = null
    var nextClauseIndex: Int = 0
    var wrapAfter: Boolean = false
    var slotLogAtStop: Int = -1
    var boolLogAtStop: Int = -1

    val hasPending: Boolean get() = pendingSlots != null

    fun unchangedSinceStop(matrix: PresolveMatrix): Boolean =
        slotLogAtStop == matrix.changeLog.slotLogSize && boolLogAtStop == matrix.changeLog.boolColLogSize

    fun recordStop(matrix: PresolveMatrix, slots: IntArray, index: Int, wrap: Boolean) {
        pendingSlots = slots
        nextClauseIndex = index
        wrapAfter = wrap
        slotLogAtStop = matrix.changeLog.slotLogSize
        boolLogAtStop = matrix.changeLog.boolColLogSize
    }

    fun clear() {
        pendingSlots = null
        nextClauseIndex = 0
        wrapAfter = false
        slotLogAtStop = -1
        boolLogAtStop = -1
    }
}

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
        resume: BceResumeState = BceResumeState(),
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult.UNCHANGED
        if (!resume.hasPending &&
            matrix.idleSince(cursor, empty = matrix.numBoolVars == 0, bools = true)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        val savedCursor = cursor.copy()
        val scope = matrix.cleanClauseColumns(objectiveBoolVars, DEFAULT_PASS_WORK_WEIGHT, control)
        var changed = scope.changed
        if (scope.interrupted) {
            cursor.restoreFrom(savedCursor)
            return MatrixPassResult(changed = changed, interrupted = true)
        }

        val resumingSameSequence = resume.pendingSlots != null && !changed && resume.unchangedSinceStop(matrix)
        val slots: IntArray
        val startIdx: Int
        var wrap: Boolean
        if (resumingSameSequence) {
            slots = resume.pendingSlots!!
            startIdx = resume.nextClauseIndex.coerceIn(0, slots.size)
            wrap = resume.wrapAfter
        } else {
            slots = scope.clauseSlots
            startIdx = 0
            wrap = false
        }
        val removed = ArrayList<Blocked>()
        val scratch = ClauseMarkScratch(2 * matrix.numBoolVars)
        val work = AttemptWork(control, DEFAULT_PASS_WORK_WEIGHT)
        var stoppedIdx = -1

        fun scanRange(from: Int, to: Int): Boolean {
            for (i in from until to) {
                if (work.stopped || control()) {
                    stoppedIdx = i
                    return false
                }
                val slot = slots[i]
                if (!matrix.isLive(slot)) continue
                val clause = matrix.factorOrNull(slot) as? Clause ?: continue
                val blocking = blockingLiteralOnMatrix(
                    matrix, slot, clause.literals, scope.eligible, scratch, work, control,
                )
                if (work.stopped) {
                    stoppedIdx = i
                    return false
                }
                if (blocking == null) continue
                matrix.tombstone(slot, control)
                if (clause.literals.size == 1) matrix.markBoolEliminated(Lit.variable(blocking))
                removed.add(Blocked(clause.literals, blocking))
                changed = true
                if (startIdx > 0) wrap = true
            }
            return true
        }

        val completedFirst = scanRange(startIdx, slots.size)
        val completedAll = if (!completedFirst) {
            false
        } else if (wrap) {
            wrap = false
            scanRange(0, startIdx)
        } else {
            true
        }
        if (removed.isNotEmpty()) {
            matrix.pushRebuild(removed.asRebuilds())
        }
        if (!completedAll || work.stopped || control()) {
            cursor.restoreFrom(savedCursor)
            val resumeAt = if (stoppedIdx >= 0) stoppedIdx else startIdx
            resume.recordStop(matrix, slots, resumeAt, wrap = wrap || changed)
            return MatrixPassResult(changed = changed, interrupted = true)
        }
        resume.clear()
        matrix.syncCursor(cursor)
        return MatrixPassResult(changed = changed)
    }

    private fun blockingLiteralOnMatrix(
        matrix: PresolveMatrix,
        selfSlot: Int,
        c: IntArray,
        eligible: BooleanArray,
        scratch: ClauseMarkScratch,
        work: AttemptWork,
        control: ExecutionControl,
    ): Int? {
        if (!work.visit()) return null
        val eligibleLits = IntArrayList()
        for (l in c) {
            if (!work.visit()) return null
            if (eligible[Lit.variable(l)]) eligibleLits.add(l)
        }
        if (eligibleLits.isEmpty()) return null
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
            if (!work.visit()) return null
            val l = eligibleLits[idx]
            if (blockedOnMatrix(matrix, selfSlot, c, l, scratch, work, control)) return l
            if (work.stopped) return null
        }
        return null
    }

    private fun blockedOnMatrix(
        matrix: PresolveMatrix,
        selfSlot: Int,
        c: IntArray,
        l: Int,
        scratch: ClauseMarkScratch,
        work: AttemptWork,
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
        val mark = scratch.litMark
        val epoch = scratch.nextEpoch()
        for (k in c) {
            if (!work.visit()) return false
            if (Lit.variable(k) != v && k < mark.size) mark[k] = epoch
        }
        for (i in opposite.indices) {
            if (!work.visit()) return false
            if (!clashesElsewhere(mark, epoch, opposite[i], v, work)) return false
        }
        return true
    }

    private fun clashesElsewhere(
        mark: IntArray,
        epoch: Int,
        d: IntArray,
        v: Int,
        work: AttemptWork,
    ): Boolean {
        for (dl in d) {
            if (!work.visit()) return false
            if (Lit.variable(dl) == v) continue
            val neg = Lit.negate(dl)
            if (neg < mark.size && mark[neg] == epoch) return true
        }
        return false
    }

    private class ClauseMarkScratch(litCount: Int) {
        val litMark = IntArray(litCount)
        private var epoch = 0

        fun nextEpoch(): Int {
            val next = ++epoch
            if (next == 0) {
                litMark.fill(0)
                epoch = 1
                return 1
            }
            return next
        }
    }

    private class AttemptWork(
        private val cancellation: ExecutionControl,
        private val workWeight: Long,
    ) {
        private var visits = 0
        var stopped = false
            private set

        fun visit(): Boolean {
            if (stopped) return false
            visits++
            cancellation.charge(workWeight)
            if ((visits and CLAUSE_SCAN_POLL_MASK) == 0 || cancellation.accounting != null) {
                if (cancellation()) stopped = true
            }
            return !stopped
        }
    }

    private class Blocked(val clause: IntArray, val blockingLit: Int)

    // Latest first: each repair forces the blocking literal of a clause the assignment leaves unsatisfied.
    private fun List<Blocked>.asRebuilds(): SourceRebuilds =
        SourceRebuilds(asReversed().map { RebuildStep.RepairClause(it.clause, it.blockingLit) })
}
