package com.eignex.klause.lp.cut

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.global.SymmetricAllDifferent
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.IntervalUnion
import com.eignex.klause.util.mergeIntervals
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.addExact

// Pairwise all-different variable groups: plain AllDifferent, SymmetricAllDifferent, and each side of Inverse,
// all injective. Both Hall-set and assignment-objective cuts are valid over any such group.
internal fun allDifferentGroups(problem: Problem): List<IntArray> {
    val groups = ArrayList<IntArray>()
    for (factor in problem.factors) {
        when (factor) {
            is AllDifferent -> if (!factor.isAffine && factor.presents.isEmpty() && factor.exceptSet.isEmpty()) {
                groups.add(factor.vars)
            }

            is SymmetricAllDifferent -> groups.add(factor.xs)

            is Inverse -> {
                groups.add(factor.f)
                groups.add(factor.g)
            }

            else -> Unit
        }
    }
    return groups
}

// The base relaxation skips all-different. For a group S, `Σ_{i∈S} x_i` lies between the sums of the |S| smallest
// and largest distinct values in the union of the `[min, max]` intervals; ignoring holes only widens the pool.
// Only the full-group Hall set is separated. Williams and Yan, "Representations of the all_different predicate
// of constraint satisfaction in integer programming", INFORMS J. Comput. 2001,
// https://doi.org/10.1287/ijoc.13.2.96.10515.
internal class AllDifferentSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.ALL_DIFFERENT

    override fun separate(ctx: CutContext): List<Cut> {
        val cuts = ArrayList<Cut>()
        for (vars in allDifferentGroups(ctx.problem)) {
            if (vars.size < 2) continue
            val cols = ctx.intColumns(vars) ?: continue
            val (minSum, maxSum) = try {
                distinctSumBounds(vars, ctx.session)
            } catch (_: ArithmeticException) {
                continue
            }
            // The Hall bounds read only the live [min, max] intervals, so the cut is global exactly
            // when those are still the declared intervals (always at the root).
            ctx.addViolatedSums(cols, minSum, maxSum, liveIntervalsAreDeclared(ctx, vars), vars, cuts)
        }
        return cuts
    }

    private fun distinctSumBounds(vars: IntArray, session: PropagationSession): Pair<Long, Long> {
        val lower = LongArrayList(vars.size)
        val upper = LongArrayList(vars.size)
        for (v in vars) {
            val domain = session.intDomain(v)
            lower.add(domain.min)
            upper.add(domain.max)
        }
        val pool = mergeIntervals(lower, upper)
        return extremeSum(pool, vars.size, largest = false) to extremeSum(pool, vars.size, largest = true)
    }

    // The sum of the `count` smallest or largest values in `pool`, or of all when it holds fewer.
    private fun extremeSum(pool: IntervalUnion, count: Int, largest: Boolean): Long {
        val from = if (largest) pool.hi else pool.lo
        val to = if (largest) pool.lo else pool.hi
        val step = if (largest) -1L else 1L
        var sum = 0L
        var left = count
        for (k in 0 until pool.lo.size) {
            val run = if (largest) pool.lo.size - 1 - k else k
            var value = from[run]
            while (left > 0) {
                sum = addExact(sum, value)
                left--
                if (value == to[run]) break
                value += step
            }
        }
        return sum
    }
}
