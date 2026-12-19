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

    private val tol = 1e-6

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
            val order = argsortBy(k) { left, right -> xstar[right].compareTo(xstar[left]) }
            val inCover = BooleanArray(k)
            var coverCount = 0
            var wsum = 0L
            for (i in order) {
                inCover[i] = true
                coverCount++
                wsum = addExact(wsum, factor.weights[i])
                if (wsum > b) break
            }
            if (wsum <= b) continue
            // Drop the lightest members while the sum still exceeds the bound.
            run {
                var cw = wsum
                val cover = IntArrayList(coverCount)
                for (i in 0 until k) if (inCover[i]) cover.add(i)
                val coverOrder = argsortBy(cover.size) { left, right ->
                    factor.weights[cover[left]].compareTo(factor.weights[cover[right]])
                }
                for (position in coverOrder) {
                    val i = cover[position]
                    if (cw - factor.weights[i] > b) {
                        inCover[i] = false
                        coverCount--
                        cw -= factor.weights[i]
                    }
                }
            }
            val r = (coverCount - 1).toLong()
            // αₖ = r − max{ Σ aᵢxᵢ : Σ wᵢxᵢ ≤ b − wₖ over lifted items, at most one per clique }. A capacity too
            // large for the DP emits the bare minimal cover.
            val liftedPos = IntArrayList(coverCount)
            val liftedCoeff = LongArrayList(coverCount)
            for (i in 0 until k) {
                if (inCover[i]) {
                    liftedPos.add(i)
                    liftedCoeff.add(1L)
                }
            }
            if (b <= MAX_LIFT_CAP && coverCount < k) {
                val groupOf = conflict.cliquePartition(factor.literals)
                val nonCover = IntArrayList(k - coverCount)
                for (i in 0 until k) if (!inCover[i]) nonCover.add(i)
                val nonCoverOrder = argsortBy(nonCover.size) { left, right ->
                    factor.weights[nonCover[right]].compareTo(factor.weights[nonCover[left]])
                }
                for (position in nonCoverOrder) {
                    val kk = nonCover[position]
                    val cap = b - factor.weights[kk]
                    val maxv = if (cap < 0) {
                        0L
                    } else {
                        gubKnapsackMax(
                            liftedPos,
                            liftedCoeff,
                            factor.weights,
                            groupOf,
                            cap.toInt(),
                        )
                    }
                    val alpha = r - maxv
                    if (alpha > 0) {
                        liftedPos.add(kk)
                        liftedCoeff.add(alpha)
                    }
                }
            }
            var lhs = 0.0
            for (t in 0 until liftedPos.size) lhs += liftedCoeff[t] * xstar[liftedPos[t]]
            if (lhs > r + tol) {
                val cutCols = IntArray(liftedPos.size) { cols[liftedPos[it]] }
                val cutCoeff = LongArray(liftedPos.size) { liftedCoeff[it] }
                cuts.add(Cut(SparseLongRow.take(cutCols, cutCoeff), Relation.LE, r, global = true))
            }
        }
        return cuts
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
        var cw = wsum
        val cover = IntArrayList(coverCount)
        for (i in 0 until k) if (inCover[i]) cover.add(i)
        val coverOrder = argsortBy(cover.size) { left, right ->
            weights[cover[left]].compareTo(weights[cover[right]])
        }
        for (position in coverOrder) {
            val i = cover[position]
            if (cw - weights[i] > b) {
                inCover[i] = false
                coverCount--
                cw -= weights[i]
            }
        }
        var rhs = (coverCount - 1).toLong()
        val liftedPos = IntArrayList(coverCount)
        val liftedCoeff = LongArrayList(coverCount)
        for (i in 0 until k) {
            if (inCover[i]) {
                liftedPos.add(i)
                liftedCoeff.add(1L)
            }
        }
        if (b <= MAX_LIFT_CAP && coverCount < k) {
            val singletonGroups = IntArray(k) { it }
            val nonCover = IntArrayList(k - coverCount)
            for (i in 0 until k) if (!inCover[i]) nonCover.add(i)
            val nonCoverOrder = argsortBy(nonCover.size) { left, right ->
                weights[nonCover[right]].compareTo(weights[nonCover[left]])
            }
            for (position in nonCoverOrder) {
                val kk = nonCover[position]
                val cap = b - weights[kk]
                val maxv = if (cap < 0L) 0L else gubKnapsackMax(
                    liftedPos, liftedCoeff, weights, singletonGroups, cap.toInt(),
                )
                val alpha = rhs - maxv
                if (alpha > 0L) {
                    liftedPos.add(kk)
                    liftedCoeff.add(alpha)
                }
            }
        }
        var lhs = 0.0
        for (t in 0 until liftedPos.size) lhs += liftedCoeff[t] * xstar[liftedPos[t]]
        if (lhs <= rhs + tol) return null
        // Uncomplement back into original LP columns: alpha * (1 - x) => -alpha * x and rhs -= alpha.
        val cutCols = IntArray(liftedPos.size)
        val cutCoeff = LongArray(liftedPos.size)
        for (t in 0 until liftedPos.size) {
            val i = liftedPos[t]
            val a = liftedCoeff[t]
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

    private companion object {
        const val MAX_LIFT_CAP: Long = 4096L
    }
}
