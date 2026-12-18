package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliques
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.MatrixParallelRows
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.asSourceDelta
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact

internal object RedundantConstraints {

    // Standalone finite entry point: runs canonical parallel-row hashing and duplicate removal on a
    // PresolveMatrix followed by phases 3-5 (subset domination, clique-implied knapsacks, vacuous globals).
    fun removeRedundantConstraints(
        problem: Problem,
        ranges: ColumnRanges,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): PassDelta {
        if (cancellation()) return PassDelta()
        if (problem.factors.all { it is Clause }) {
            val drops = MatrixParallelRows.deduplicateClausesOnly(problem.factors, cancellation)
                ?: return PassDelta()
            val afterP1 = if (drops.isEmpty()) {
                problem.factors.asList()
            } else {
                val droppedSet = IntHashSet(drops.size).apply { for (i in drops) add(i) }
                problem.factors.filterIndexed { i, _ -> i !in droppedSet }
            }
            val afterP5 = applyPhases3To5(problem, ranges, afterP1, cancellation, null)
            return deltaFromSurvivors(problem.factors, afterP5)
        }

        val matrix = if (problem is BakedProblem) {
            PresolveMatrixCodec.loadFinite(problem, control = cancellation, foldSingleVar = false)
        } else {
            PresolveMatrixCodec.load(problem, control = cancellation, foldSingleVar = false)
        } ?: return PassDelta()
        val parallel = MatrixParallelRows()
        val p12 = parallel.reconcile(matrix, cancellation)
        if (p12.infeasible) return PassDelta(infeasible = true)
        if (p12.interrupted) return PassDelta()

        val factors = problem.factors
        val origCount = factors.size
        val survivors = ArrayList<Factor>(matrix.liveSlotCount)
        val survivorOrigIdx = IntArrayList(matrix.liveSlotCount)
        val addedFactors = ArrayList<Factor>()
        val addedPos = IntArrayList()

        for (slot in 0 until origCount) {
            if (!matrix.isLive(slot)) continue
            val origin = matrix.originOrNull(slot)
            val nl = matrix.factorOrNull(slot)
            if (nl != null) {
                survivors.add(nl)
                survivorOrigIdx.add(slot)
            } else if (origin != null) {
                survivors.add(origin)
                survivorOrigIdx.add(slot)
            } else {
                val row = checkNotNull(matrix.rowOrNull(slot))
                for (emitted in PresolveMatrixCodec.materializeRow(row)) {
                    addedPos.add(survivors.size)
                    addedFactors.add(emitted)
                    survivors.add(emitted)
                    survivorOrigIdx.add(-1)
                }
            }
        }
        for (slot in origCount until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            val nl = matrix.factorOrNull(slot)
            if (nl != null) {
                addedPos.add(survivors.size)
                addedFactors.add(nl)
                survivors.add(nl)
                survivorOrigIdx.add(-1)
            } else {
                val row = checkNotNull(matrix.rowOrNull(slot))
                for (emitted in PresolveMatrixCodec.materializeRow(row)) {
                    addedPos.add(survivors.size)
                    addedFactors.add(emitted)
                    survivors.add(emitted)
                    survivorOrigIdx.add(-1)
                }
            }
        }

        val out5 = applyPhases3To5(problem, ranges, survivors, cancellation, null)
        val keptOriginal = BooleanArray(origCount)
        val keptAdded = ArrayList<Factor>(addedFactors.size)
        var p = 0
        for (k in survivors.indices) {
            val f = survivors[k]
            if (p < out5.size && out5[p] === f) {
                p++
                val orig = survivorOrigIdx[k]
                if (orig >= 0) keptOriginal[orig] = true else keptAdded.add(f)
            }
        }
        val dropped = IntArrayList()
        for (i in 0 until origCount) {
            if (!keptOriginal[i]) dropped.add(i)
        }
        if (dropped.isEmpty() && keptAdded.isEmpty()) return PassDelta()
        return PassDelta(droppedIndices = dropped.toIntArray(), addedFactors = keptAdded)
    }

    // Phases 1, 2 and 4 justify each drop by another retained row, never by a column's extent. Phases 3 and 5
    // charge a column its whole width, so here they decline any row or global mentioning an open column side.
    fun removeRedundantSourceConstraints(
        problem: Problem,
        cancellation: ExecutionControl,
    ): SourceDelta = removeRedundantConstraints(
        problem, ColumnRanges.of(problem.intBounds), cancellation,
    ).asSourceDelta()

    // Phases 3-5 over the post-parallel-row factor list: variable-subset domination, clique-implied
    // knapsacks, and vacuous globals.
    internal fun applyPhases3To5(
        problem: Problem,
        ranges: ColumnRanges,
        factors: List<Factor>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        subsets: SubsetDomination? = null,
    ): List<Factor> {
        val out3 = (subsets ?: SubsetDomination()).removeDominated(problem, ranges, factors, cancellation)
        val out4 = dropCliqueImpliedKnapsacks(out3, cancellation)
        return if (problem.numIntVars == 0) out4 else out4.filterNot { isVacuousGlobal(it, ranges) }
    }

    private fun deltaFromSurvivors(original: Array<Factor>, survivors: List<Factor>): PassDelta {
        if (survivors.size == original.size) return PassDelta()
        val dropped = IntArrayList(original.size - survivors.size)
        var p = 0
        for (i in original.indices) {
            if (p < survivors.size && original[i] === survivors[p]) p++ else dropped.add(i)
        }
        return PassDelta(dropped.toIntArray())
    }

    // An AllDifferent over pairwise-disjoint `[min, max]` intervals can never prune, for every variant:
    // absence and excepted values only relax it. Hole-induced disjointness is not claimed.
    private fun isVacuousGlobal(factor: Factor, ranges: ColumnRanges): Boolean {
        if (factor !is AllDifferent || factor.vars.size < 2) return false
        // Disjointness is a claim about where each column can sit, so a column with an open side leaves
        // it unmade rather than tested against an invented endpoint.
        if (!ranges.allClosed(factor.vars)) return false
        var prevMax = Long.MIN_VALUE
        for (v in factor.vars.sortedBy { ranges.min(it) }) {
            if (ranges.min(v) <= prevMax) return false
            if (ranges.max(v) > prevMax) prevMax = ranges.max(v)
        }
        return true
    }

    // Drops a knapsack `sum(w_j * l_j) <= b` (positive weights) whose maximal activity, with each
    // at-most-one clique contributing only its largest weight, is already `<= b`. Only
    // maximalPersistentAmoCliques (backed by Cardinality / Clause, never a knapsack) are used so a
    // clique implied by a knapsack cannot justify dropping the constraint it rests on.
    private fun dropCliqueImpliedKnapsacks(factors: List<Factor>, cancellation: ExecutionControl): List<Factor> {
        val candidates = ArrayList<Pair<Int, LinearRow>>()
        for ((i, f) in factors.withIndex()) {
            if (f is Clause) continue
            val row = (f.linearForm as? LinearForm.Conjunction)?.rows?.singleOrNull() ?: continue
            if (row.relation == LinearOp.LE && row.isLongUnconditional &&
                (0 until row.size).all { Term.isBool(row.ref(it)) && row.coeff(it) > 0L }
            ) {
                candidates.add(i to row)
            }
        }
        if (candidates.isEmpty()) return factors
        val cliques = maximalPersistentAmoCliques(factors, cancellation)
        if (cliques.isEmpty()) return factors
        val dropped = IntHashSet()
        for ((i, row) in candidates) {
            if (cliqueImpliesKnapsack(row, cliques)) dropped.add(i)
        }
        if (dropped.isEmpty()) return factors
        return factors.filterIndexed { i, _ -> i !in dropped }
    }

    private fun cliqueImpliesKnapsack(knapsack: LinearRow, cliques: List<Set<Int>>): Boolean = try {
        cliqueActivityWithinBound(knapsack, cliques)
    } catch (_: CheckedLongOverflowException) {
        false
    }

    private fun cliqueActivityWithinBound(knapsack: LinearRow, cliques: List<Set<Int>>): Boolean {
        val weightByLit = MutableIntLongMap(knapsack.size)
        for (i in 0 until knapsack.size) {
            val literal = Term.lit(knapsack.ref(i))
            weightByLit.put(literal, addExact(weightByLit.getOrDefault(literal, 0L), knapsack.coeff(i)))
        }
        val assigned = IntHashSet()
        var activity = 0L
        for (clique in cliques) {
            var maxW = 0L
            var any = false
            for (lit in clique) {
                if (lit in assigned) continue
                val w = weightByLit.getOrDefault(lit, 0L)
                if (w == 0L) continue
                any = true
                assigned.add(lit)
                if (w > maxW) maxW = w
            }
            if (any) activity = addExact(activity, maxW)
        }
        weightByLit.forEach { lit, weight -> if (lit !in assigned) activity = addExact(activity, weight) }
        return activity <= knapsack.bound
    }
}
