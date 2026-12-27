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
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.subExact

// A cover `C` with `Σ_C w_i > b` gives `Σ_{i∈C} x_i ≤ |C| − 1`. The violated cover is found greedily by fractional
// value, minimised, then sequentially up-lifted (Crowder, Johnson and Padberg, "Solving large-scale zero-one
// linear programming problems", Oper. Res. 1983, https://doi.org/10.1287/opre.31.5.803). The lifting max is a
// GUB knapsack over at-most-one cliques, which strengthens the lift. Negative weights and negated literals are
// complemented to positive `w_i > 0` before cover search and uncomplemented when emitting the cut.
internal class KnapsackCoverSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.KNAPSACK_COVER

    @Suppress("CyclomaticComplexMethod")
    override fun separate(ctx: CutContext): List<Cut> {
        if (ctx.workLimit <= 0L || ctx.cancellation()) return emptyList()
        val work = KnapsackCoverWork(ctx.cancellation, ctx.onWork, ctx.workLimit)
        val cuts = ArrayList<Cut>()
        val conflict by lazy(LazyThreadSafetyMode.NONE) { ConflictGraph(ctx.problem, work) }
        try {
            work.checkpoint()
            for (factor in ctx.problem.factors) {
                work.visit()
                if (factor is Linear && factor.isPlainIntegerRow && factor.vars.size >= 2) {
                    val row = factor.integerConstants ?: continue
                    if (factor.op == LinearOp.LE || factor.op == LinearOp.EQ) {
                        separateLinearKnapsack(ctx, conflict, work, factor.vars, row.bound, flip = false) {
                            row.coeff(it)
                        }?.let(cuts::add)
                    }
                    if (factor.op == LinearOp.GE || factor.op == LinearOp.EQ) {
                        separateLinearKnapsack(ctx, conflict, work, factor.vars, row.bound, flip = true) {
                            row.coeff(it)
                        }?.let(cuts::add)
                    }
                    continue
                }
                if (factor !is PseudoBoolean || !permitsLongPseudoBoolean(factor.constants) ||
                    factor.literals.size < 2
                ) continue
                if (factor.op == PbOp.LE || factor.op == PbOp.EQ) {
                    separatePbKnapsack(ctx, conflict, work, factor, flip = false)?.let(cuts::add)
                }
                if (factor.op == PbOp.GE || factor.op == PbOp.EQ) {
                    separatePbKnapsack(ctx, conflict, work, factor, flip = true)?.let(cuts::add)
                }
            }
        } catch (_: KnapsackCoverStopped) {
            // Only complete cuts reach the output.
        } finally {
            work.flush()
        }
        return cuts
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun separatePbKnapsack(
        ctx: CutContext,
        conflict: ConflictGraph,
        work: KnapsackCoverWork,
        factor: PseudoBoolean,
        flip: Boolean,
    ): Cut? = try {
        val k = factor.literals.size
        work.visit(k)
        val cols = IntArray(k)
        val normLits = IntArray(k)
        val weights = LongArray(k)
        val xstar = DoubleArray(k)
        var b = if (flip) subExact(0L, factor.bound) else factor.bound
        var count = 0
        for (i in 0 until k) {
            val rawW = factor.weights[i]
            val w = if (flip) subExact(0L, rawW) else rawW
            if (w == 0L) continue
            val rawLit = factor.literals[i]
            val col = ctx.relaxation.boolColOf[Lit.variable(rawLit)]
            if (col < 0) return null
            val normLit: Int
            val posW: Long
            if (w > 0L) {
                normLit = rawLit
                posW = w
            } else {
                posW = subExact(0L, w)
                normLit = Lit.negate(rawLit)
                b = addExact(b, posW)
            }
            cols[count] = col
            normLits[count] = normLit
            weights[count] = posW
            val p = ctx.primalOf(col)
            xstar[count] = if (Lit.isPositive(normLit)) p else 1.0 - p
            count++
        }
        if (count < 2 || b < 0L) return null
        val effCols = if (count == k) cols else cols.copyOf(count)
        val effLits = if (count == k) normLits else normLits.copyOf(count)
        val effWeights = if (count == k) weights else weights.copyOf(count)
        val effXstar = if (count == k) xstar else xstar.copyOf(count)
        val cover = liftedCover(effWeights, b, effXstar, ctx.tuning.maxCoverLiftCapacity, work) {
            conflict.cliquePartition(effLits)
        } ?: return null
        var rhs = cover.rhs
        if (cover.activity(effXstar) <= rhs + cutViolationTolerance(ctx.feasibilityTolerance)) return null
        work.visit(cover.size)
        val coeffByCol = MutableIntLongMap()
        for (t in 0 until cover.size) {
            val idx = cover.positions[t]
            val a = cover.coefficients[t]
            val col = effCols[idx]
            if (Lit.isPositive(effLits[idx])) {
                coeffByCol.put(col, addExact(coeffByCol.getOrDefault(col, 0L), a))
            } else {
                coeffByCol.put(col, subExact(coeffByCol.getOrDefault(col, 0L), a))
                rhs = subExact(rhs, a)
            }
        }
        val terms = SparseLongRow.of(coeffByCol)
        if (terms.size == 0) return null
        Cut(terms, Relation.LE, rhs, global = true, family = CutFamily.KNAPSACK_COVER)
    } catch (_: CheckedLongOverflowException) {
        null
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
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private inline fun liftedCover(
        weights: LongArray,
        b: Long,
        xstar: DoubleArray,
        maxLiftCapacity: Long,
        work: KnapsackCoverWork,
        groups: () -> IntArray,
    ): LiftedCover? {
        val k = weights.size
        work.visit(k.toLong() * searchCost(k))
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
        work.visit(coverCount.toLong() * searchCost(coverCount))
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
            work.visit(nonCover.size.toLong() * searchCost(nonCover.size))
            val nonCoverOrder = argsortBy(nonCover.size) { left, right ->
                weights[nonCover[right]].compareTo(weights[nonCover[left]])
            }
            for (position in nonCoverOrder) {
                work.visit()
                val candidate = nonCover[position]
                val cap = b - weights[candidate]
                val best = if (cap < 0L) 0L else gubKnapsackMax(
                    positions, coefficients, weights, groupOf, cap.toInt(), work,
                )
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
    @Suppress("LongParameterList")
    private fun gubKnapsackMax(
        lifted: IntArrayList,
        coeff: LongArrayList,
        weights: LongArray,
        groupOf: IntArray,
        cap: Int,
        work: KnapsackCoverWork,
    ): Long {
        work.visit(lifted.size.toLong() + cap + 1L)
        val byGroup = MutableIntObjectMap<IntArrayList>()
        for (t in 0 until lifted.size) byGroup.getOrPut(groupOf[lifted[t]]) { IntArrayList() }.add(t)
        val dp = LongArray(cap + 1)
        val next = LongArray(cap + 1)
        byGroup.forEach { _, idxs ->
            work.visit(cap + 1)
            dp.copyInto(next)
            idxs.forEach { t ->
                val w = weights[lifted[t]]
                if (w > cap) return@forEach
                val wi = w.toInt()
                work.visit(cap - wi + 1)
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private fun separateLinearKnapsack(
        ctx: CutContext,
        conflict: ConflictGraph,
        work: KnapsackCoverWork,
        vars: IntArray,
        rawBound: Long,
        flip: Boolean,
        coeffOf: (Int) -> Long,
    ): Cut? = try {
        val k = vars.size
        work.visit(k)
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
        val keys = IntArray(k) { i -> ConflictGraph.intLiteralKey(vars[i], complemented[i]) }
        val cover = liftedCover(weights, b, xstar, ctx.tuning.maxCoverLiftCapacity, work) {
            conflict.cliquePartition(keys)
        } ?: return null
        var rhs = cover.rhs
        if (cover.activity(xstar) <= rhs + cutViolationTolerance(ctx.feasibilityTolerance)) return null
        work.visit(cover.size)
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

internal class KnapsackCoverWork(
    private val cancellation: ExecutionControl,
    private val onWork: (Long) -> Unit,
    workLimit: Long = CutTuning.DEFAULT.separatorWorkLimit,
) {
    private var remaining = workLimit
    private var pending = 0L

    fun visit(units: Int = 1) = visit(units.toLong())

    fun visit(units: Long) {
        if (units > remaining) throw KnapsackCoverStopped()
        remaining -= units
        pending += units
        if (pending >= SEPARATOR_POLL_BATCH) checkpoint()
    }

    fun checkpoint() {
        flush()
        if (cancellation()) throw KnapsackCoverStopped()
    }

    fun flush() {
        if (pending == 0L) return
        val units = pending
        pending = 0L
        cancellation.charge(units)
        onWork(units)
    }
}

private class KnapsackCoverStopped : RuntimeException()
