package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList

// Resumable degree-ordered candidate collection and bottom-up stable merge sort for bounded variable elimination.
internal class BveCandidateOrderState {
    internal val stop = MatrixChangeCursor()
    private var initialized: Boolean = false
    private var numBoolVars: Int = -1

    internal var nextVar: Int = 0
    internal val candidates = IntArrayList()
    internal var degrees: IntArray = IntArray(0)
    internal var collectDone: Boolean = false

    internal var sortSrc: IntArray = IntArray(0)
    internal var sortDst: IntArray = IntArray(0)
    internal var sortWidth: Int = 1
    internal var sortLeft: Int = 0
    internal var sortMid: Int = 0
    internal var sortRight: Int = 0
    internal var sortI: Int = 0
    internal var sortJ: Int = 0
    internal var sortK: Int = 0
    internal var sortInRun: Boolean = false

    val hasPending: Boolean get() = initialized

    fun matches(matrix: PresolveMatrix): Boolean =
        initialized && numBoolVars == matrix.numBoolVars && matrix.changeLog.unchangedSince(stop, bools = true)

    fun resetFor(matrix: PresolveMatrix) {
        val nb = matrix.numBoolVars
        initialized = true
        numBoolVars = nb
        nextVar = 0
        candidates.clear()
        degrees = IntArray(nb)
        collectDone = false
        sortSrc = IntArray(0)
        sortDst = IntArray(0)
        sortWidth = 1
        sortLeft = 0
        sortMid = 0
        sortRight = 0
        sortI = 0
        sortJ = 0
        sortK = 0
        sortInRun = false
        matrix.syncCursor(stop)
    }

    fun clear() {
        stop.reset()
        initialized = false
        numBoolVars = -1
        nextVar = 0
        candidates.clear()
        degrees = IntArray(0)
        collectDone = false
        sortSrc = IntArray(0)
        sortDst = IntArray(0)
        sortWidth = 1
        sortLeft = 0
        sortMid = 0
        sortRight = 0
        sortI = 0
        sortJ = 0
        sortK = 0
        sortInRun = false
    }
}

internal class BveResume : ClauseSweepResume() {
    val candidateOrder = BveCandidateOrderState()

    override val hasPending: Boolean
        get() = super.hasPending || candidateOrder.hasPending

    override fun clear() {
        super.clear()
        candidateOrder.clear()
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
        resume: BveResume = BveResume(),
    ): MatrixPassResult {
        matrix.resultWithoutPass(
            cursor, control, empty = matrix.numBoolVars == 0, bools = true, resuming = resume.hasPending,
        )?.let { return it }

        val scope = matrix.cleanClauseColumns(objectiveBoolVars, DEFAULT_PASS_WORK_WEIGHT, control, resume.columns)
        if (scope.interrupted) return MatrixPassResult(changed = scope.changed, interrupted = true)
        val sweep = resume.begin(matrix, bools = true) {
            candidateOrderOnMatrix(matrix, scope.eligible, control, resume.candidateOrder)
                ?: run {
                    resume.columns.acknowledgeOwnEdits(matrix)
                    return MatrixPassResult(changed = scope.changed, interrupted = true)
                }
        }
        if (scope.changed) sweep.markChanged()

        val eliminations = ArrayList<VarElim>()
        val marks = GenerationMarks(2 * matrix.numBoolVars)
        var refuted = false
        val completed = sweep.visitAll { v ->
            if (control()) return@visitAll false
            if (v >= scope.eligible.size || !scope.eligible[v]) return@visitAll true
            when (eliminateVarOnMatrix(v, matrix, eliminations, marks, control)) {
                Outcome.KEPT -> true
                Outcome.ELIMINATED -> {
                    resume.columns.markIneligible(v)
                    sweep.markChanged()
                    true
                }
                Outcome.STOPPED -> false
                Outcome.REFUTED -> {
                    refuted = true
                    false
                }
            }
        }
        if (refuted) matrix.markInfeasible()
        if (eliminations.isNotEmpty()) matrix.pushRebuild(eliminations.asRebuilds())
        if (refuted) {
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.REFUTED
        }
        val result = resume.end(matrix, cursor, sweep, completed && !control())
        if (result.interrupted) resume.columns.acknowledgeOwnEdits(matrix)
        return result
    }

    @Suppress("ReturnCount")
    private fun candidateOrderOnMatrix(
        matrix: PresolveMatrix,
        eligible: BooleanArray,
        control: ExecutionControl,
        state: BveCandidateOrderState,
    ): IntArray? {
        if (!state.matches(matrix)) state.resetFor(matrix)
        val nb = matrix.numBoolVars
        if (!state.collectDone) {
            val occ = matrix.occurrences
            while (state.nextVar < nb) {
                val v = state.nextVar
                if (eligible[v]) {
                    val deg = occ.boolDegree(v)
                    if (deg > 0) {
                        state.candidates.add(v)
                        state.degrees[v] = deg
                    }
                }
                state.nextVar = v + 1
                if (control.stoppedAfter(DEFAULT_PASS_WORK_WEIGHT)) {
                    matrix.syncCursor(state.stop)
                    return null
                }
            }
            state.collectDone = true
            state.sortSrc = state.candidates.toIntArray()
            state.sortDst = IntArray(state.sortSrc.size)
            state.sortWidth = 1
            state.sortLeft = 0
            state.sortInRun = false
            if (control()) {
                matrix.syncCursor(state.stop)
                return null
            }
        }
        val order = resumeStableMergeSort(matrix, state, control) ?: return null
        state.clear()
        return if (control()) null else order
    }

    @Suppress("ReturnCount")
    private fun resumeStableMergeSort(
        matrix: PresolveMatrix,
        state: BveCandidateOrderState,
        control: ExecutionControl,
    ): IntArray? {
        val n = state.sortSrc.size
        if (n <= 1) return state.sortSrc
        val degrees = state.degrees
        while (state.sortWidth < n) {
            val width = state.sortWidth
            while (state.sortLeft < n) {
                if (!state.sortInRun) {
                    val left = state.sortLeft
                    state.sortMid = minOf(left + width, n)
                    state.sortRight = minOf(left + width * 2, n)
                    state.sortI = left
                    state.sortJ = state.sortMid
                    state.sortK = left
                    state.sortInRun = true
                }
                if (!mergeSortRun(matrix, state, degrees, control)) return null
                state.sortInRun = false
                state.sortLeft += width * 2
            }
            val tmp = state.sortSrc
            state.sortSrc = state.sortDst
            state.sortDst = tmp
            state.sortWidth = width * 2
            state.sortLeft = 0
        }
        return state.sortSrc
    }

    @Suppress("ReturnCount")
    private fun mergeSortRun(
        matrix: PresolveMatrix,
        state: BveCandidateOrderState,
        degrees: IntArray,
        control: ExecutionControl,
    ): Boolean {
        val src = state.sortSrc
        val dst = state.sortDst
        val mid = state.sortMid
        val right = state.sortRight
        var i = state.sortI
        var j = state.sortJ
        var k = state.sortK
        while (i < mid && j < right) {
            dst[k++] = if (degrees[src[i]] <= degrees[src[j]]) src[i++] else src[j++]
            if (control.stoppedAfter(DEFAULT_PASS_WORK_WEIGHT)) {
                state.sortI = i
                state.sortJ = j
                state.sortK = k
                matrix.syncCursor(state.stop)
                return false
            }
        }
        while (i < mid) {
            dst[k++] = src[i++]
            if (control.stoppedAfter(DEFAULT_PASS_WORK_WEIGHT)) {
                state.sortI = i
                state.sortJ = j
                state.sortK = k
                matrix.syncCursor(state.stop)
                return false
            }
        }
        while (j < right) {
            dst[k++] = src[j++]
            if (control.stoppedAfter(DEFAULT_PASS_WORK_WEIGHT)) {
                state.sortI = i
                state.sortJ = j
                state.sortK = k
                matrix.syncCursor(state.stop)
                return false
            }
        }
        state.sortI = i
        state.sortJ = j
        state.sortK = k
        return true
    }

    private enum class Outcome { KEPT, ELIMINATED, STOPPED, REFUTED }

    private fun eliminateVarOnMatrix(
        v: Int,
        matrix: PresolveMatrix,
        eliminations: ArrayList<VarElim>,
        marks: GenerationMarks,
        control: ExecutionControl,
    ): Outcome {
        val work = ClauseWork(control, pollEveryMeteredVisit = false)
        if (!work.visit()) return Outcome.STOPPED
        val posLit = Lit.make(v, true)
        val negLit = Lit.make(v, false)
        val posSlots = IntArrayList()
        val negSlots = IntArrayList()
        val posLits = ArrayList<IntArray>()
        val negLits = ArrayList<IntArray>()
        val slots = matrix.liveBoolSlots(v, control)
        for (slot in slots) {
            if (!work.visit()) return Outcome.STOPPED
            val clause = matrix.factorOrNull(slot) as? Clause ?: return Outcome.KEPT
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
        if (posLits.isEmpty() && negLits.isEmpty()) return Outcome.KEPT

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
            val resolvent = IntArrayList()
            for (a in posLits.indices) {
                for (b in negLits.indices) {
                    if (!work.visit()) return Outcome.STOPPED
                    val r = resolve(posLits[a], negLits[b], v, marks, resolvent, work)
                    if (work.stopped) return Outcome.STOPPED
                    if (r == null) continue
                    if (r.isEmpty()) return Outcome.REFUTED
                    r.sort()
                    if (seen.add(ClauseKey(r))) {
                        addedVolume += r.size
                        if (addedVolume > removedVolume) return Outcome.KEPT
                        out.add(r)
                    }
                    if (out.size > clauses.size) return Outcome.KEPT
                }
            }
            resolvents = out
        }

        if (control()) return Outcome.STOPPED
        for (k in 0 until posSlots.size) matrix.tombstone(posSlots[k], control)
        for (k in 0 until negSlots.size) matrix.tombstone(negSlots[k], control)
        for (r in resolvents) {
            if (r.size == 1) {
                val lit = r[0]
                matrix.pinBool(Lit.variable(lit), Lit.isPositive(lit), control)
                if (matrix.infeasible) return Outcome.REFUTED
            }
            matrix.addFactor(Clause(r), implied = false, control = control)
        }
        matrix.markBoolEliminated(v)
        eliminations.add(VarElim(v, clauses))
        return Outcome.ELIMINATED
    }

    // Null for a tautology.
    private fun resolve(
        c1: IntArray,
        c2: IntArray,
        v: Int,
        marks: GenerationMarks,
        out: IntArrayList,
        work: ClauseWork,
    ): IntArray? {
        marks.clear()
        out.clear()
        for (l in c1) {
            if (!work.visit()) return null
            if (Lit.variable(l) == v) continue
            if (Lit.negate(l) in marks) return null
            if (marks.add(l)) out.add(l)
        }
        for (l in c2) {
            if (!work.visit()) return null
            if (Lit.variable(l) == v) continue
            if (Lit.negate(l) in marks) return null
            if (marks.add(l)) out.add(l)
        }
        return out.toIntArray()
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
