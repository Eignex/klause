package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList

// Resumable candidate sequence retained across interrupted BVE rounds on one PresolveMatrix.
internal class BveResumeState {
    var pendingOrder: IntArray? = null
    var nextCandidateIndex: Int = 0
    var wrapAfter: Boolean = false
    var slotLogAtStop: Int = -1
    var boolLogAtStop: Int = -1

    val hasPending: Boolean get() = pendingOrder != null

    fun unchangedSinceStop(matrix: PresolveMatrix): Boolean =
        slotLogAtStop == matrix.changeLog.slotLogSize && boolLogAtStop == matrix.changeLog.boolColLogSize

    fun recordStop(matrix: PresolveMatrix, order: IntArray, index: Int, wrap: Boolean) {
        pendingOrder = order
        nextCandidateIndex = index
        wrapAfter = wrap
        slotLogAtStop = matrix.changeLog.slotLogSize
        boolLogAtStop = matrix.changeLog.boolColLogSize
    }

    fun clear() {
        pendingOrder = null
        nextCandidateIndex = 0
        wrapAfter = false
        slotLogAtStop = -1
        boolLogAtStop = -1
    }
}

// Bounded variable elimination over the pure-SAT part of the model. A Boolean `v` is eliminated by
// replacing every clause on `v` with the non-tautological resolvents of its two polarities, only when
// neither the clause count nor the literal volume grows; a monotone `v`'s clauses simply drop. Only
// objective-free variables occurring solely in clean all-Boolean clauses qualify. The eliminated `v` is
// left unconstrained, so this is not solution-set preserving; `asRebuilds` recovers its value.
// N. Eén, A. Biere, "Effective preprocessing in SAT through variable and clause elimination", SAT 2005,
// https://doi.org/10.1007/11499107_5.
internal object BoundedVariableElimination {

    // Bounded variable elimination directly on PresolveMatrix + MatrixOccurrenceIndex + MatrixChangeCursor.
    // Verifies each candidate Boolean variable appears only in live clean Clause slots (and is not pinned
    // without a covering unit clause), tombstones resolved clauses, adds resolvents (folding 1-lit via
    // matrix.pinBool and 0-lit via matrix.markInfeasible), and pushes RebuildStep.SatisfyClauses in
    // reverse elimination order.
    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
        resume: BveResumeState = BveResumeState(),
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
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

        val resumingSameSequence = resume.pendingOrder != null && !changed && resume.unchangedSinceStop(matrix)
        val order: IntArray
        val startIdx: Int
        var wrap: Boolean
        if (resumingSameSequence) {
            order = resume.pendingOrder!!
            startIdx = resume.nextCandidateIndex.coerceIn(0, order.size)
            wrap = resume.wrapAfter
        } else {
            val built = candidateOrderOnMatrix(matrix, scope.eligible, control)
            if (built == null) {
                cursor.restoreFrom(savedCursor)
                return MatrixPassResult(changed = changed, interrupted = true)
            }
            order = built
            startIdx = 0
            wrap = false
        }

        val eliminations = ArrayList<VarElim>()
        val scratch = ResolveScratch(2 * matrix.numBoolVars)
        var stoppedIdx = -1

        fun scanRange(from: Int, to: Int): Int {
            for (i in from until to) {
                if (control()) {
                    stoppedIdx = i
                    return 0
                }
                val v = order[i]
                if (v >= scope.eligible.size || !scope.eligible[v]) continue
                val outcome = eliminateVarOnMatrix(v, matrix, eliminations, scratch, control)
                if (outcome == -1) return -1
                if (outcome == 1) {
                    changed = true
                    if (startIdx > 0) wrap = true
                }
                if (outcome == -2) {
                    stoppedIdx = i
                    return 0
                }
            }
            return 1
        }

        val firstStatus = scanRange(startIdx, order.size)
        val status = when {
            firstStatus != 1 -> firstStatus
            wrap -> {
                wrap = false
                scanRange(0, startIdx)
            }
            else -> 1
        }
        if (status == -1) {
            matrix.markInfeasible()
            if (eliminations.isNotEmpty()) matrix.pushRebuild(eliminations.asRebuilds())
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.REFUTED
        }
        if (eliminations.isNotEmpty()) {
            matrix.pushRebuild(eliminations.asRebuilds())
        }
        if (status == 0 || control()) {
            cursor.restoreFrom(savedCursor)
            val resumeAt = if (stoppedIdx >= 0) stoppedIdx else startIdx
            resume.recordStop(matrix, order, resumeAt, wrap = wrap || changed)
            return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = true)
        }
        resume.clear()
        matrix.syncCursor(cursor)
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible)
    }

    private fun candidateOrderOnMatrix(
        matrix: PresolveMatrix,
        eligible: BooleanArray,
        control: ExecutionControl,
    ): IntArray? {
        val nb = matrix.numBoolVars
        val occ = matrix.occurrences
        val candidates = IntArrayList()
        val degrees = LongArray(nb)
        for (v in 0 until nb) {
            if (control.stoppedAfter(DEFAULT_PASS_WORK_WEIGHT)) return null
            if (!eligible[v]) continue
            val deg = occ.boolDegree(v)
            if (deg == 0) continue
            candidates.add(v)
            degrees[v] = deg.toLong()
        }
        if (control()) return null
        var order = candidates.toIntArray()
        var scratch = IntArray(order.size)
        var width = 1
        while (width < order.size) {
            var lo = 0
            while (lo < order.size) {
                val mid = minOf(lo.toLong() + width, order.size.toLong()).toInt()
                val hi = minOf(mid.toLong() + width, order.size.toLong()).toInt()
                var left = lo
                var right = mid
                for (out in lo until hi) {
                    if (control.stoppedAfter(DEFAULT_PASS_WORK_WEIGHT)) return null
                    scratch[out] = if (left < mid && (right >= hi || degrees[order[left]] <= degrees[order[right]])) {
                        order[left++]
                    } else {
                        order[right++]
                    }
                }
                lo = hi
            }
            val previous = order
            order = scratch
            scratch = previous
            if (width > order.size / 2) break
            width *= 2
        }
        return if (control()) null else order
    }

    // Returns -1 if an empty resolvent proved infeasibility, -2 if interrupted by cancellation,
    // 1 if v was eliminated, 0 otherwise.
    private fun eliminateVarOnMatrix(
        v: Int,
        matrix: PresolveMatrix,
        eliminations: ArrayList<VarElim>,
        scratch: ResolveScratch,
        control: ExecutionControl,
    ): Int {
        val work = PivotWork(control, DEFAULT_PASS_WORK_WEIGHT)
        if (!work.visit()) return -2
        val posLit = Lit.make(v, true)
        val negLit = Lit.make(v, false)
        val posSlots = IntArrayList()
        val negSlots = IntArrayList()
        val posLits = ArrayList<IntArray>()
        val negLits = ArrayList<IntArray>()
        val slots = matrix.liveBoolSlots(v, control)
        for (slot in slots) {
            if (!work.visit()) return -2
            val clause = matrix.factorOrNull(slot) as? Clause ?: return 0
            val lits = clause.literals
            var hasPos = false
            var hasNeg = false
            for (l in lits) {
                if (l == posLit) hasPos = true else if (l == negLit) hasNeg = true
            }
            if (hasPos && hasNeg) continue
            if (hasPos) {
                posSlots.add(slot)
                posLits.add(lits)
            } else if (hasNeg) {
                negSlots.add(slot)
                negLits.add(lits)
            }
        }
        if (posLits.isEmpty() && negLits.isEmpty()) return 0

        val clauses = ArrayList<IntArray>(posLits.size + negLits.size)
        clauses.addAll(posLits)
        clauses.addAll(negLits)

        val resolvents: List<IntArray>
        if (posLits.isEmpty() || negLits.isEmpty()) {
            resolvents = emptyList()
        } else {
            val removedVolume = clauses.sumOf { it.size.toLong() }
            var addedVolume = 0L
            val out = ArrayList<IntArray>()
            val seen = HashSet<ClauseKey>()
            for (a in posLits.indices) {
                for (b in negLits.indices) {
                    if (!work.visit()) return -2
                    val r = resolve(posLits[a], negLits[b], v, scratch, work)
                    if (work.stopped) return -2
                    if (r == null) continue
                    if (r.isEmpty()) return -1
                    r.sort()
                    if (seen.add(ClauseKey(r))) {
                        addedVolume += r.size
                        if (addedVolume > removedVolume) return 0
                        out.add(r)
                    }
                    if (out.size > clauses.size) return 0
                }
            }
            resolvents = out
        }

        if (control()) return -2
        for (k in 0 until posSlots.size) matrix.tombstone(posSlots[k], control)
        for (k in 0 until negSlots.size) matrix.tombstone(negSlots[k], control)
        for (r in resolvents) {
            if (r.size == 1) {
                val lit = r[0]
                matrix.pinBool(Lit.variable(lit), Lit.isPositive(lit), control)
                if (matrix.infeasible) return -1
            }
            matrix.addFactor(Clause(r), implied = false, control = control)
        }
        matrix.markBoolEliminated(v)
        eliminations.add(VarElim(v, clauses))
        return 1
    }

    // Null for a tautology.
    private fun resolve(
        c1: IntArray,
        c2: IntArray,
        v: Int,
        scratch: ResolveScratch,
        work: PivotWork,
    ): IntArray? {
        val mark = scratch.litMark
        val epoch = scratch.nextEpoch()
        val buf = scratch.buf
        buf.clear()
        for (l in c1) {
            if (!work.visit()) return null
            if (Lit.variable(l) == v) continue
            if (mark[Lit.negate(l)] == epoch) return null
            if (mark[l] != epoch) {
                mark[l] = epoch
                buf.add(l)
            }
        }
        for (l in c2) {
            if (!work.visit()) return null
            if (Lit.variable(l) == v) continue
            if (mark[Lit.negate(l)] == epoch) return null
            if (mark[l] != epoch) {
                mark[l] = epoch
                buf.add(l)
            }
        }
        return buf.toIntArray()
    }

    private class ResolveScratch(litCount: Int) {
        val litMark = IntArray(litCount)
        val buf = IntArrayList()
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

    private class PivotWork(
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
            if ((visits and CLAUSE_SCAN_POLL_MASK) == 0 && cancellation()) stopped = true
            return !stopped
        }
    }

    private class ClauseKey(val literals: IntArray) {
        private val hash = literals.contentHashCode()
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean = other is ClauseKey && literals.contentEquals(other.literals)
    }

    private class VarElim(val v: Int, val clauses: List<IntArray>)

    // Latest first, so a variable whose clauses mention a later-eliminated one reads its recovered value.
    // Each recovered variable satisfies its clauses; resolution guarantees no two clauses force opposite
    // polarities.
    private fun List<VarElim>.asRebuilds(): SourceRebuilds =
        SourceRebuilds(asReversed().map { RebuildStep.SatisfyClauses(it.v, it.clauses) })
}
