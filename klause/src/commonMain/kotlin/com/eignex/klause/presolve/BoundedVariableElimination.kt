package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor
import com.eignex.util.arrays.stableMergeSort
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList

internal class BveResume : ClauseSweepResume() {
    val candidateOrder = ResumablePassWork<IntArray>()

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
// left unconstrained, so this is not solution-set preserving; `SatisfyClauses` recovers its value.
// N. Eén, A. Biere, "Effective preprocessing in SAT through variable and clause elimination", SAT 2005,
// https://doi.org/10.1007/11499107_5.
internal object BoundedVariableElimination {

    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
        resume: BveResume = BveResume(),
    ): MatrixPassResult = resume.eliminate(matrix, cursor, objectiveBoolVars, control, {
        candidateOrderOnMatrix(matrix, it.eligible, control, resume.candidateOrder)
    }) { sweep, eligible, marks, eliminations ->
        sweep.visitAll { v ->
            if (control()) return@visitAll false
            if (v >= eligible.size || !eligible[v]) return@visitAll true
            when (eliminateVarOnMatrix(v, matrix, eliminations, marks, control)) {
                Outcome.KEPT -> true
                Outcome.ELIMINATED -> {
                    eligible[v] = false
                    sweep.markChanged()
                    true
                }
                Outcome.STOPPED -> false
                Outcome.REFUTED -> {
                    matrix.markInfeasible()
                    false
                }
            }
        }
    }

    private fun candidateOrderOnMatrix(
        matrix: PresolveMatrix,
        eligible: BooleanArray,
        control: ExecutionControl,
        work: ResumablePassWork<IntArray>,
    ): IntArray? {
        val order = work.advance(matrix, control, bools = true) { currentControl ->
            val nb = matrix.numBoolVars
            val occ = matrix.occurrences
            val candidates = IntArrayList()
            val degrees = IntArray(nb)
            var minDeg = Int.MAX_VALUE
            var maxDeg = 0
            for (v in 0 until nb) {
                if (eligible[v]) {
                    val deg = occ.boolDegree(v)
                    if (deg > 0) {
                        candidates.add(v)
                        degrees[v] = deg
                        if (deg < minDeg) minDeg = deg
                        if (deg > maxDeg) maxDeg = deg
                    }
                }
                if (currentControl().stoppedAfter(DEFAULT_PASS_WORK_WEIGHT)) pauseAt(0L)
            }
            if (currentControl()()) pauseAt(0L)
            val n = candidates.size
            val span = maxDeg - minDeg
            if (n <= 1 || span == 0) return@advance candidates.toIntArray()
            if (span > n) {
                stableMergeSort(candidates.toIntArray(), IntArray(n), { a, b -> degrees[a] <= degrees[b] }) {
                    if (currentControl().stoppedAfter(DEFAULT_PASS_WORK_WEIGHT)) pauseAt(0L)
                }
            } else {
                countingSortByDegree(candidates, degrees, minDeg, span, currentControl)
            }
        } ?: return null
        return if (control()) null else order
    }

    private suspend fun WorkCursor<IntArray>.countingSortByDegree(
        candidates: IntArrayList,
        degrees: IntArray,
        minDeg: Int,
        span: Int,
        currentControl: () -> ExecutionControl,
    ): IntArray {
        val n = candidates.size
        val counts = IntArray(span + 1)
        for (i in 0 until n) {
            counts[degrees[candidates[i]] - minDeg]++
            if (currentControl().stoppedAfter()) pauseAt(0L)
        }
        var offset = 0
        for (b in 0..span) {
            val count = counts[b]
            counts[b] = offset
            offset += count
            if (currentControl().stoppedAfter()) pauseAt(0L)
        }
        val out = IntArray(n)
        for (i in 0 until n) {
            val v = candidates[i]
            out[counts[degrees[v] - minDeg]++] = v
            if (currentControl().stoppedAfter()) pauseAt(0L)
        }
        return out
    }

    private enum class Outcome { KEPT, ELIMINATED, STOPPED, REFUTED }

    private fun eliminateVarOnMatrix(
        v: Int,
        matrix: PresolveMatrix,
        eliminations: ArrayList<RebuildStep>,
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

        val clauses = posLits + negLits
        val resolvents = if (posLits.isEmpty() || negLits.isEmpty()) {
            emptyList()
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
            out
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
        eliminations.add(RebuildStep.SatisfyClauses(v, clauses))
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
}
