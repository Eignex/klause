package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.statesBinary
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.subExact

// A cover `C` with `Σ_C w_i > b` gives `Σ_{i∈C} x_i ≤ |C| − 1`. The violated cover is found greedily by fractional
// value, minimised, then sequentially up-lifted (Crowder, Johnson and Padberg, "Solving large-scale zero-one
// linear programming problems", Oper. Res. 1983, https://doi.org/10.1287/opre.31.5.803). The lifting max is a
// GUB knapsack over at-most-one cliques, which strengthens the lift. Mixed-sign rows would need complementing
// and are skipped.
internal class KnapsackCoverSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.KNAPSACK_COVER

    override fun separate(ctx: CutContext): List<Cut> {
        val cuts = ArrayList<Cut>()
        val conflict by lazy(LazyThreadSafetyMode.NONE) { ConflictGraph(ctx.problem) }
        for (factor in ctx.problem.factors) {
            if (factor is Linear && factor.isPlainIntegerRow && factor.vars.size >= 2) {
                val row = factor.integerConstants ?: continue
                if (factor.op == LinearOp.LE || factor.op == LinearOp.EQ) {
                    separateLinearKnapsack(ctx, factor.vars, row.bound, flip = false, { row.coeff(it) })?.let(cuts::add)
                }
                if (factor.op == LinearOp.GE || factor.op == LinearOp.EQ) {
                    separateLinearKnapsack(ctx, factor.vars, row.bound, flip = true, { row.coeff(it) })?.let(cuts::add)
                }
                continue
            }
            if (factor !is PseudoBoolean || !permitsLongPseudoBoolean(factor.constants) ||
                factor.op != PbOp.LE
            ) continue
            if (factor.weights.any { it <= 0 } || factor.literals.any { !Lit.isPositive(it) }) continue
            val k = factor.literals.size
            if (k < 2) continue
            val b = factor.bound
            val cols = IntArray(k)
            val xstar = DoubleArray(k)
            var ok = true
            for (i in 0 until k) {
                val col = ctx.relaxation.boolColOf[Lit.variable(factor.literals[i])]
                if (col < 0) {
                    ok = false
                    break
                }
                cols[i] = col
                xstar[i] = ctx.primalOf(col)
            }
            if (!ok) continue
            val cover = liftedCover(factor.weights, b, xstar, ctx.tuning.maxCoverLiftCapacity) {
                conflict.cliquePartition(factor.literals)
            } ?: continue
            if (cover.activity(xstar) > cover.rhs + cutViolationTolerance(ctx.feasibilityTolerance)) {
                val cutCols = IntArray(cover.size) { cols[cover.positions[it]] }
                val cutCoeff = LongArray(cover.size) { cover.coefficients[it] }
                cuts.add(Cut(SparseLongRow.take(cutCols, cutCoeff), Relation.LE, cover.rhs, global = true))
            }
        }
        return cuts
    }

    // `Σ coefficients(t)·x(positions(t)) ≤ rhs` over positions in the separated row.
    private class LiftedCover(val positions: IntArrayList, val coefficients: LongArrayList, val rhs: Long) {
        val size: Int get() = positions.size

        fun activity(xstar: DoubleArray): Double {
            var lhs = 0.0
            for (t in 0 until size) lhs += coefficients[t] * xstar[positions[t]]
            return lhs
        }
    }

    // Null when all weights together fit the bound `b`. [groups] assigns each position its at-most-one clique.
    private inline fun liftedCover(
        weights: LongArray,
        b: Long,
        xstar: DoubleArray,
        maxLiftCapacity: Long,
        groups: () -> IntArray,
    ): LiftedCover? {
        val k = weights.size
        val order = argsortBy(k) { left, right -> xstar[right].compareTo(xstar[left]) }
        val inCover = BooleanArray(k)
        var coverCount = 0
        var wsum = 0L
        for (i in order) {
            inCover[i] = true
            coverCount++
            wsum = addExact(wsum, weights[i])
            if (wsum > b) break
        }
        if (wsum <= b) return null
        // Drop the lightest members while the sum still exceeds the bound.
        val cover = IntArrayList(coverCount)
        for (i in 0 until k) if (inCover[i]) cover.add(i)
        val coverOrder = argsortBy(cover.size) { left, right ->
            weights[cover[left]].compareTo(weights[cover[right]])
        }
        for (position in coverOrder) {
            val i = cover[position]
            if (wsum - weights[i] > b) {
                inCover[i] = false
                coverCount--
                wsum -= weights[i]
            }
        }
        val rhs = (coverCount - 1).toLong()
        // αₖ = rhs − max{ Σ aᵢxᵢ : Σ wᵢxᵢ ≤ b − wₖ over lifted items, at most one per clique }. A capacity too
        // large for the DP leaves the bare minimal cover.
        val positions = IntArrayList(coverCount)
        val coefficients = LongArrayList(coverCount)
        for (i in 0 until k) {
            if (inCover[i]) {
                positions.add(i)
                coefficients.add(1L)
            }
        }
        if (b <= maxLiftCapacity && b < Int.MAX_VALUE.toLong() && coverCount < k) {
            val groupOf = groups()
            val nonCover = IntArrayList(k - coverCount)
            for (i in 0 until k) if (!inCover[i]) nonCover.add(i)
            val nonCoverOrder = argsortBy(nonCover.size) { left, right ->
                weights[nonCover[right]].compareTo(weights[nonCover[left]])
            }
            for (position in nonCoverOrder) {
                val candidate = nonCover[position]
                val cap = b - weights[candidate]
                val best = if (cap < 0L) 0L else gubKnapsackMax(positions, coefficients, weights, groupOf, cap.toInt())
                val alpha = rhs - best
                if (alpha > 0L) {
                    positions.add(candidate)
                    coefficients.add(alpha)
                }
            }
        }
        return LiftedCover(positions, coefficients, rhs)
    }

    // Ignoring cross-group conflicts keeps the lifting max an over-estimate, so the coefficients stay valid.
    // A DP over capacity, one clique group at a time so each group contributes at most one item.
    private fun gubKnapsackMax(
        lifted: IntArrayList,
        coeff: LongArrayList,
        weights: LongArray,
        groupOf: IntArray,
        cap: Int,
    ): Long {
        val byGroup = MutableIntObjectMap<IntArrayList>()
        for (t in 0 until lifted.size) byGroup.getOrPut(groupOf[lifted[t]]) { IntArrayList() }.add(t)
        val dp = LongArray(cap + 1)
        val next = LongArray(cap + 1)
        byGroup.forEach { _, idxs ->
            dp.copyInto(next)
            idxs.forEach { t ->
                val w = weights[lifted[t]]
                if (w > cap) return@forEach
                val wi = w.toInt()
                val v = coeff[t]
                // dp[c - w] is the pre-group value, so at most one item from the group is taken.
                for (c in cap downTo wi) {
                    val cand = dp[c - wi] + v
                    if (cand > next[c]) next[c] = cand
                }
            }
            next.copyInto(dp)
        }
        return dp[cap]
    }

    private fun separateLinearKnapsack(
        ctx: CutContext,
        vars: IntArray,
        rawBound: Long,
        flip: Boolean,
        coeffOf: (Int) -> Long,
    ): Cut? = try {
        val k = vars.size
        val cols = IntArray(k)
        val weights = LongArray(k)
        val complemented = BooleanArray(k)
        val xstar = DoubleArray(k)
        var b = if (flip) subExact(0L, rawBound) else rawBound
        for (i in 0 until k) {
            val v = vars[i]
            if (!ctx.problem.statesBinary(v)) return null
            val col = ctx.relaxation.intColOf[v]
            if (col < 0) return null
            val raw = coeffOf(i)
            val w = if (flip) subExact(0L, raw) else raw
            if (w == 0L) return null
            cols[i] = col
            if (w > 0L) {
                weights[i] = w
                complemented[i] = false
                xstar[i] = ctx.primalOf(col)
            } else {
                val pos = subExact(0L, w)
                weights[i] = pos
                complemented[i] = true
                b = addExact(b, pos)
                xstar[i] = 1.0 - ctx.primalOf(col)
            }
        }
        if (b < 0L) return null
        val cover = liftedCover(weights, b, xstar, ctx.tuning.maxCoverLiftCapacity) { IntArray(k) { it } }
            ?: return null
        var rhs = cover.rhs
        if (cover.activity(xstar) <= rhs + cutViolationTolerance(ctx.feasibilityTolerance)) return null
        // Uncomplement back into original LP columns: alpha * (1 - x) => -alpha * x and rhs -= alpha.
        val cutCols = IntArray(cover.size)
        val cutCoeff = LongArray(cover.size)
        for (t in 0 until cover.size) {
            val i = cover.positions[t]
            val a = cover.coefficients[t]
            cutCols[t] = cols[i]
            if (complemented[i]) {
                cutCoeff[t] = subExact(0L, a)
                rhs = subExact(rhs, a)
            } else {
                cutCoeff[t] = a
            }
        }
        Cut(SparseLongRow.take(cutCols, cutCoeff), Relation.LE, rhs, global = true, family = CutFamily.KNAPSACK_COVER)
    } catch (_: CheckedLongOverflowException) {
        null
    }
}
