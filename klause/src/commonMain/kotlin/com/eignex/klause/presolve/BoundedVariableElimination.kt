package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList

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
        resume: SweepResume = SweepResume(),
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (!resume.hasPending &&
            matrix.idleSince(cursor, empty = matrix.numBoolVars == 0, bools = true)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        val scope = matrix.cleanClauseColumns(objectiveBoolVars, DEFAULT_PASS_WORK_WEIGHT, control)
        if (scope.interrupted) return MatrixPassResult(changed = scope.changed, interrupted = true)
        val sweep = resume.begin(matrix, bools = true) {
            candidateOrderOnMatrix(matrix, scope.eligible, control)
                ?: return MatrixPassResult(changed = scope.changed, interrupted = true)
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
        return resume.end(matrix, cursor, sweep, completed && !control())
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
