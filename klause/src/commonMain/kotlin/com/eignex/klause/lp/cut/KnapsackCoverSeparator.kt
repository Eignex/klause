package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.sqrt

// Cover and generalized knapsack-MIR cuts over PseudoBoolean and bounded plain-integer Linear rows:
//
// 1. Binary terms `y_i ∈ {0, 1}` (including mixed rows whose non-binary terms are nonnegative after shifting to
//    `y_j >= 0`, so dropping them stays globally valid): greedy cover `Σ_C w_i > b`, minimization, and sequential
//    up-lifting via a value-indexed GUB DP (`minWeight[0..rhs]`) over at-most-one cliques (Crowder, Johnson and
//    Padberg, Oper. Res. 1983, https://doi.org/10.1287/opre.31.5.803). Indexing by lifted value `rhs = |C| - 1`
//    instead of row capacity `b` keeps lifting `O(|lifted| * rhs)` for arbitrarily large capacities. Heavy general
//    integer terms (`min(U_j, b / w_j) <= rhs`) are lifted sequentially into the same DP.
// 2. Bounded non-binary integer covers `Σ_{i∈C} w_i·y_i <= b` with `0 <= y_i <= U_i` and excess
//    `λ = Σ_C w_i·U_i - b > 0`: in complemented `ȳ_i = U_i - y_i >= 0`, `Σ_C w_i·ȳ_i >= λ`. Exact integer MIR
//    for any divisor `d >= 1` (`λ = (η - 1)d + r_0`, `1 <= r_0 <= d`) yields
//    `Σ_C (⌊w_i/d⌋·r_0 + min(w_i mod d, r_0))·ȳ_i >= η·r_0` in pure `Long` arithmetic with zero float rounding.
internal class KnapsackCoverSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.KNAPSACK_COVER

    @Suppress("CyclomaticComplexMethod")
    override fun separate(ctx: CutContext): List<Cut> {
        if (ctx.workLimit <= 0L || ctx.cancellation()) return emptyList()
        return separateMetered(ctx) { work, cuts ->
            val conflict by lazy(LazyThreadSafetyMode.NONE) { ConflictGraph(ctx.problem, work) }
            for (factor in ctx.problem.factors) {
                work.visit()
                if (factor is Linear && factor.isPlainIntegerRow && factor.vars.size >= 2) {
                    val row = factor.integerConstants ?: continue
                    if (factor.op == LinearOp.LE || factor.op == LinearOp.EQ) {
                        separateLinearKnapsack(ctx, conflict, work, factor.vars, row, flip = false, cuts)
                    }
                    if (factor.op == LinearOp.GE || factor.op == LinearOp.EQ) {
                        separateLinearKnapsack(ctx, conflict, work, factor.vars, row, flip = true, cuts)
                    }
                    continue
                }
                if (factor !is PseudoBoolean || factor.literals.size < 2) continue
                if (!permitsLongPseudoBoolean(factor.constants, work::visit)) continue
                if (factor.op == PbOp.LE || factor.op == PbOp.EQ) {
                    separatePbKnapsack(ctx, conflict, work, factor, flip = false)?.let(cuts::add)
                }
                if (factor.op == PbOp.GE || factor.op == PbOp.EQ) {
                    separatePbKnapsack(ctx, conflict, work, factor, flip = true)?.let(cuts::add)
                }
            }
        }
    }

    private fun separatePbKnapsack(
        ctx: CutContext,
        conflict: ConflictGraph,
        work: SeparationWork,
        factor: PseudoBoolean,
        flip: Boolean,
    ): Cut? = separateBinaryKnapsack(
        ctx, conflict, work, factor.literals.size, factor.bound, flip,
        coefficient = { factor.weights[it] },
        negated = { !Lit.isPositive(factor.literals[it]) },
        column = { ctx.relaxation.boolColOf[Lit.variable(factor.literals[it])] },
        literal = { i, complemented -> Lit.make(Lit.variable(factor.literals[i]), !complemented) },
    )

    // Normalized `Σ weights[i] * y[i] <= b` where `y[i] = x[i] - seat[i]` (or `seat[i] - x[i]` when complemented),
    // with `y[i] >= 0`, `weights[i] > 0`, and `span[i] = hi - lo` (`-1L` when unbounded above).
    @Suppress("LongParameterList")
    private class NormalizedRow(
        val count: Int,
        val b: Long,
        val vars: IntArray,
        val cols: IntArray,
        val complemented: BooleanArray,
        val seats: LongArray,
        val spans: LongArray,
        val weights: LongArray,
        val ystar: DoubleArray,
        val isStdZeroOne: BooleanArray,
    )

    // Normalizes a plain-integer Linear row into nonnegative shifted/complemented variables with positive weights.
    // Returns null if any nonzero term lacks an LP column or the required global bound, or on Long overflow.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun normalizeLinearRow(
        ctx: CutContext,
        work: SeparationWork,
        vars: IntArray,
        row: IntegerConstants,
        flip: Boolean,
    ): NormalizedRow? {
        val k = vars.size
        work.visit(k)
        val outVars = IntArray(k)
        val cols = IntArray(k)
        val complemented = BooleanArray(k)
        val seats = LongArray(k)
        val spans = LongArray(k)
        val weights = LongArray(k)
        val ystar = DoubleArray(k)
        val isStdZeroOne = BooleanArray(k)
        var b = if (flip) subExact(0L, row.bound) else row.bound
        var count = 0
        for (i in 0 until k) {
            val raw = row.coeff(i)
            if (raw == 0L) continue
            val v = vars[i]
            val col = ctx.relaxation.intColOf[v]
            if (col < 0) return null
            val w = if (flip) subExact(0L, raw) else raw
            val hasLo = ctx.statesLowerBound(v)
            val hasHi = ctx.statesUpperBound(v)
            val dom = ctx.rootDomain(v)
            val p = ctx.primalOf(col)
            if (w > 0L) {
                if (!hasLo) return null
                val lo = dom.min
                val span = if (hasHi) subExact(dom.max, lo) else -1L
                if (span < -1L) return null
                b = subExact(b, mulExact(w, lo))
                if (span == 0L) continue
                outVars[count] = v
                cols[count] = col
                complemented[count] = false
                seats[count] = lo
                spans[count] = span
                weights[count] = w
                ystar[count] = p - lo.toDouble()
                isStdZeroOne[count] = span == 1L && lo == 0L
                count++
            } else {
                if (!hasHi) return null
                val hi = dom.max
                val posW = subExact(0L, w)
                val span = if (hasLo) subExact(hi, dom.min) else -1L
                if (span < -1L) return null
                b = addExact(b, mulExact(posW, hi))
                if (span == 0L) continue
                outVars[count] = v
                cols[count] = col
                complemented[count] = true
                seats[count] = hi
                spans[count] = span
                weights[count] = posW
                ystar[count] = hi.toDouble() - p
                isStdZeroOne[count] = span == 1L && hi == 1L
                count++
            }
        }
        if (count < 2 || b < 0L) return null
        return NormalizedRow(count, b, outVars, cols, complemented, seats, spans, weights, ystar, isStdZeroOne)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private fun separateLinearKnapsack(
        ctx: CutContext,
        conflict: ConflictGraph,
        work: SeparationWork,
        vars: IntArray,
        row: IntegerConstants,
        flip: Boolean,
        cuts: MutableList<Cut>,
    ) {
        try {
            val norm = normalizeLinearRow(ctx, work, vars, row, flip) ?: return
            var binaryCount = 0
            var nonBinaryBoundedCount = 0
            for (i in 0 until norm.count) {
                when {
                    norm.spans[i] == 1L -> binaryCount++
                    norm.spans[i] >= 2L -> nonBinaryBoundedCount++
                }
            }
            var emittedBinary = false
            if (binaryCount >= 2) {
                separateMixedBinaryCover(ctx, conflict, work, norm, binaryCount)?.let {
                    cuts.add(it)
                    emittedBinary = true
                }
            }
            if (nonBinaryBoundedCount > 0) {
                separateGeneralizedIntegerCover(ctx, work, norm, emittedBinary)?.let(cuts::add)
            }
        } catch (_: CheckedLongOverflowException) {
            return
        }
    }

    // Separates a lifted binary cover on `Σ_{i∈B} w_i·y_i <= b` (dropping nonnegative non-binary terms `w_j·y_j >= 0`),
    // then sequentially lifts any heavy general-integer terms `j ∈ G` whose maximum feasible value fits within `rhs`.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun separateMixedBinaryCover(
        ctx: CutContext,
        conflict: ConflictGraph,
        work: SeparationWork,
        norm: NormalizedRow,
        binaryCount: Int,
    ): Cut? {
        val binIdx = IntArray(binaryCount)
        val binWeights = LongArray(binaryCount)
        val binYstar = DoubleArray(binaryCount)
        val binLits = IntArray(binaryCount)
        val genIdx = IntArrayList(norm.count - binaryCount)
        var bPos = 0
        var nextSynthKey = Int.MAX_VALUE
        for (i in 0 until norm.count) {
            if (norm.spans[i] == 1L) {
                binIdx[bPos] = i
                binWeights[bPos] = norm.weights[i]
                binYstar[bPos] = norm.ystar[i]
                // Shifted binary variables (`lo != 0`) are not registered in ConflictGraph; assign a unique positive
                // key that never appears in the graph so each stays in its own singleton clique.
                binLits[bPos] = if (norm.isStdZeroOne[i]) {
                    ConflictGraph.intLiteralKey(norm.vars[i], norm.complemented[i])
                } else {
                    nextSynthKey--
                }
                bPos++
            } else {
                genIdx.add(i)
            }
        }
        val lifted = liftedCoverWithDp(binWeights, norm.b, binYstar, ctx.tuning.maxCoverLiftCapacity, work) {
            conflict.cliquePartition(binLits)
        } ?: return null

        val coverCols = IntArrayList(lifted.size + genIdx.size)
        val coverCoeffs = LongArrayList(lifted.size + genIdx.size)
        var activity = 0.0
        for (t in 0 until lifted.size) {
            val orig = binIdx[lifted.positions[t]]
            val a = lifted.coefficients[t]
            coverCols.add(orig)
            coverCoeffs.add(a)
            activity += a.toDouble() * norm.ystar[orig]
        }

        // Sequentially lift heavy general-integer terms `y_j >= 0` when the DP table is available.
        val minWeight = lifted.minWeight
        val rhs = lifted.rhs
        if (minWeight != null && genIdx.size > 0 && rhs > 0L) {
            val genOrder = argsortBy(genIdx.size) { left, right ->
                norm.weights[genIdx[right]].compareTo(norm.weights[genIdx[left]])
            }
            for (pos in genOrder) {
                work.visit()
                val orig = genIdx[pos]
                val wj = norm.weights[orig]
                val maxByCap = norm.b / wj
                val span = norm.spans[orig]
                val maxT = if (span > 0L) minOf(span, maxByCap) else maxByCap
                // If `y_j = rhs + 1` fits in `b` alone, `alpha_j * (rhs + 1) <= rhs => alpha_j = 0`.
                if (maxT > rhs) continue
                var alpha = rhs
                if (maxT == 0L) {
                    // `wj > b` forces `y_j = 0` in every feasible solution; any positive weight is valid, use `rhs`.
                    alpha = rhs
                } else {
                    for (t in 1L..maxT) {
                        val cap = norm.b - t * wj
                        val best = maxValueUnder(minWeight, cap)
                        val bound = (rhs - best) / t
                        if (bound < alpha) alpha = bound
                        if (alpha <= 0L) break
                    }
                }
                if (alpha > 0L) {
                    coverCols.add(orig)
                    coverCoeffs.add(alpha)
                    activity += alpha.toDouble() * norm.ystar[orig]
                    if (maxT > 0L) {
                        updateMinWeightGroup(minWeight, wj, alpha, maxT.toInt(), work)
                    }
                }
            }
        }

        if (activity <= rhs.toDouble() + cutViolationTolerance(ctx.feasibilityTolerance)) return null
        return unshiftNormalizedCut(norm, coverCols, coverCoeffs, rhs, work)
    }

    // Generalized bounded integer cover + exact integer MIR cuts over all finitely bounded terms `0 <= y_i <= U_i`.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun separateGeneralizedIntegerCover(
        ctx: CutContext,
        work: SeparationWork,
        norm: NormalizedRow,
        skipPureBinaryCover: Boolean,
    ): Cut? {
        val bounded = IntArrayList(norm.count)
        for (i in 0 until norm.count) {
            if (norm.spans[i] >= 1L) bounded.add(i)
        }
        val m = bounded.size
        if (m < 2) return null
        work.visit(m.toLong() * searchCost(m))
        val fill = DoubleArray(m) { pos ->
            val i = bounded[pos]
            norm.ystar[i] / norm.spans[i].toDouble()
        }
        val order = argsortBy(m) { left, right -> fill[right].compareTo(fill[left]) }
        val inCover = BooleanArray(m)
        val termMax = LongArray(m) { pos ->
            val i = bounded[pos]
            mulExact(norm.weights[i], norm.spans[i])
        }
        var coverCount = 0
        var wsum = 0L
        for (pos in order) {
            inCover[pos] = true
            coverCount++
            wsum = addExact(wsum, termMax[pos])
            if (wsum > norm.b) break
        }
        if (wsum <= norm.b) return null
        val cover = IntArrayList(coverCount)
        for (pos in 0 until m) if (inCover[pos]) cover.add(pos)
        work.visit(coverCount.toLong() * searchCost(coverCount))
        val minOrder = argsortBy(cover.size) { left, right ->
            termMax[cover[left]].compareTo(termMax[cover[right]])
        }
        for (idx in minOrder) {
            val pos = cover[idx]
            if (wsum - termMax[pos] > norm.b) {
                inCover[pos] = false
                coverCount--
                wsum -= termMax[pos]
            }
        }
        val cOrig = IntArray(coverCount)
        val cWeights = LongArray(coverCount)
        val cSpans = LongArray(coverCount)
        val cBarY = DoubleArray(coverCount)
        var hasNonBinary = false
        var maxWeight = 0L
        var ci = 0
        for (pos in 0 until m) {
            if (!inCover[pos]) continue
            val orig = bounded[pos]
            cOrig[ci] = orig
            val w = norm.weights[orig]
            val u = norm.spans[orig]
            cWeights[ci] = w
            cSpans[ci] = u
            cBarY[ci] = u.toDouble() - norm.ystar[orig]
            if (u >= 2L) hasNonBinary = true
            if (w > maxWeight) maxWeight = w
            ci++
        }
        if (skipPureBinaryCover && !hasNonBinary) return null
        val lambda = subExact(wsum, norm.b)
        if (lambda <= 0L || maxWeight <= 0L) return null

        // Collect candidate divisors: `maxWeight` plus up to `maxCoverMirDivisors` distinct fractional cover weights.
        val divisors = LongArrayList(ctx.tuning.maxCoverMirDivisors + 1)
        divisors.add(maxWeight)
        if (ctx.tuning.maxCoverMirDivisors > 0) {
            val fracOrder = argsortBy(coverCount) { left, right ->
                fractionality(cBarY[right]).compareTo(fractionality(cBarY[left]))
            }
            val fracTol = cutViolationTolerance(ctx.feasibilityTolerance)
            for (idx in fracOrder) {
                if (divisors.size >= ctx.tuning.maxCoverMirDivisors + 1) break
                if (fractionality(cBarY[idx]) <= fracTol) break
                val d = cWeights[idx]
                if (!containsLong(divisors, d)) divisors.add(d)
            }
        }

        val tol = cutViolationTolerance(ctx.feasibilityTolerance)
        var bestCoeffs: LongArray? = null
        var bestRhsBar = 0L
        var bestEfficacy = 0.0
        val trialCoeffs = LongArray(coverCount)
        for (di in 0 until divisors.size) {
            work.visit(coverCount)
            val d = divisors[di]
            val eta = (lambda - 1L) / d + 1L
            val r0 = lambda - mulExact(eta - 1L, d)
            if (r0 == d) continue
            var rhsBar = mulExact(eta, r0)
            var g = rhsBar
            for (t in 0 until coverCount) {
                val w = cWeights[t]
                val q = w / d
                val rem = w % d
                val c = addExact(mulExact(q, r0), minOf(rem, r0))
                trialCoeffs[t] = c
                if (c != 0L) g = gcdLong(g, c)
            }
            if (g > 1L) {
                rhsBar /= g
                for (t in 0 until coverCount) trialCoeffs[t] /= g
            }
            var lhsBar = 0.0
            var normSq = 0.0
            for (t in 0 until coverCount) {
                val cd = trialCoeffs[t].toDouble()
                lhsBar += cd * cBarY[t]
                normSq += cd * cd
            }
            val violation = rhsBar.toDouble() - lhsBar
            if (violation <= tol || !(normSq > 0.0)) continue
            val efficacy = violation / sqrt(normSq)
            if (efficacy > bestEfficacy) {
                bestEfficacy = efficacy
                bestCoeffs = trialCoeffs.copyOf()
                bestRhsBar = rhsBar
            }
        }
        val chosen = bestCoeffs ?: return null
        // `Σ c_t * (U_t - y_t) >= rhsBar` <=> `Σ c_t * y_t <= Σ c_t * U_t - rhsBar`.
        var rhsY = subExact(0L, bestRhsBar)
        val outIdx = IntArrayList(coverCount)
        val outCoeff = LongArrayList(coverCount)
        for (t in 0 until coverCount) {
            val c = chosen[t]
            if (c == 0L) continue
            rhsY = addExact(rhsY, mulExact(c, cSpans[t]))
            outIdx.add(cOrig[t])
            outCoeff.add(c)
        }
        return unshiftNormalizedCut(norm, outIdx, outCoeff, rhsY, work)
    }

    // Maps `Σ coeffs[t] * y[indices[t]] <= rhsY` back to original LP column coordinates `x`.
    private fun unshiftNormalizedCut(
        norm: NormalizedRow,
        indices: IntArrayList,
        coeffs: LongArrayList,
        rhsY: Long,
        work: SeparationWork,
    ): Cut? {
        val m = indices.size
        if (m == 0) return null
        work.visit(m)
        val cutCols = IntArray(m)
        val cutCoeff = LongArray(m)
        var rhs = rhsY
        for (t in 0 until m) {
            val i = indices[t]
            val a = coeffs[t]
            val seat = norm.seats[i]
            cutCols[t] = norm.cols[i]
            if (norm.complemented[i]) {
                // `a * (hi - x) => -a * x` and `rhs -= a * hi`.
                cutCoeff[t] = subExact(0L, a)
                if (seat != 0L) rhs = subExact(rhs, mulExact(a, seat))
            } else {
                // `a * (x - lo) => +a * x` and `rhs += a * lo`.
                cutCoeff[t] = a
                if (seat != 0L) rhs = addExact(rhs, mulExact(a, seat))
            }
        }
        val terms = SparseLongRow.take(cutCols, cutCoeff)
        if (terms.size == 0) return null
        return Cut(terms, Relation.LE, rhs, global = true, family = CutFamily.KNAPSACK_COVER)
    }

    // The row over `k` binary terms, each `x` or, when `negated`, `1 - x` of its column. A term of coefficient zero is
    // left out, and any other term without a column withholds the cut.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private inline fun separateBinaryKnapsack(
        ctx: CutContext,
        conflict: ConflictGraph,
        work: SeparationWork,
        k: Int,
        rawBound: Long,
        flip: Boolean,
        coefficient: (Int) -> Long,
        negated: (Int) -> Boolean,
        column: (Int) -> Int,
        literal: (Int, Boolean) -> Int,
    ): Cut? {
        try {
            work.visit(k)
            val cols = IntArray(k)
            val literals = IntArray(k)
            val complemented = BooleanArray(k)
            val weights = LongArray(k)
            val xstar = DoubleArray(k)
            var b = if (flip) subExact(0L, rawBound) else rawBound
            var count = 0
            for (i in 0 until k) {
                val col = column(i)
                val raw = coefficient(i)
                if (raw == 0L) continue
                if (col < 0) return null
                val w = if (flip) subExact(0L, raw) else raw
                val posW = if (w > 0L) w else subExact(0L, w)
                if (w < 0L) b = addExact(b, posW)
                cols[count] = col
                complemented[count] = negated(i) != (w < 0L)
                literals[count] = literal(i, complemented[count])
                weights[count] = posW
                val p = ctx.primalOf(col)
                xstar[count] = if (complemented[count]) 1.0 - p else p
                count++
            }
            if (count < 2 || b < 0L) return null
            val effLits = if (count == k) literals else literals.copyOf(count)
            val effWeights = if (count == k) weights else weights.copyOf(count)
            val effXstar = if (count == k) xstar else xstar.copyOf(count)
            val cover = liftedCoverWithDp(effWeights, b, effXstar, ctx.tuning.maxCoverLiftCapacity, work) {
                conflict.cliquePartition(effLits)
            } ?: return null
            var rhs = cover.rhs
            if (cover.activity(effXstar) <= rhs + cutViolationTolerance(ctx.feasibilityTolerance)) return null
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
            val terms = SparseLongRow.take(cutCols, cutCoeff)
            if (terms.size == 0) return null
            return Cut(terms, Relation.LE, rhs, global = true, family = CutFamily.KNAPSACK_COVER)
        } catch (_: CheckedLongOverflowException) {
            return null
        }
    }

    // `Σ coefficients(t)·x(positions(t)) ≤ rhs` over positions in the separated row, carrying the final
    // value-indexed minimum-weight DP table when lifting ran so general-integer terms can lift sequentially.
    private class LiftedCover(
        val positions: IntArrayList,
        val coefficients: LongArrayList,
        val rhs: Long,
        val minWeight: LongArray?,
    ) {
        val size: Int get() = positions.size

        fun activity(xstar: DoubleArray): Double {
            var lhs = 0.0
            for (t in 0 until size) lhs += coefficients[t] * xstar[positions[t]]
            return lhs
        }
    }

    // Null when all weights together fit the bound `b`. [groups] assigns each position its at-most-one clique.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private inline fun liftedCoverWithDp(
        weights: LongArray,
        b: Long,
        xstar: DoubleArray,
        maxLiftRhs: Long,
        work: SeparationWork,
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
        // αₖ = rhs − max{ Σ aᵢxᵢ : Σ wᵢxᵢ ≤ b − wₖ over lifted items, at most one per clique }.
        val positions = IntArrayList(coverCount)
        val coefficients = LongArrayList(coverCount)
        for (i in 0 until k) {
            if (inCover[i]) {
                positions.add(i)
                coefficients.add(1L)
            }
        }
        var minWeight: LongArray? = null
        if (rhs <= maxLiftRhs && rhs < Int.MAX_VALUE.toLong() && rhs > 0L) {
            val rhsInt = rhs.toInt()
            val groupOf = groups()
            val groupCount = MutableIntIntMap()
            for (t in 0 until positions.size) {
                val g = groupOf[positions[t]]
                groupCount.put(g, groupCount.getOrDefault(g, 0) + 1)
            }
            minWeight = gubMinWeight(positions, coefficients, weights, groupOf, rhsInt, excludeGroup = -1, work)
            if (coverCount < k) {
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
                    val candGroup = groupOf[candidate]
                    val sharesGroup = groupCount.getOrDefault(candGroup, 0) > 0
                    val best = if (cap < 0L) {
                        0L
                    } else if (sharesGroup) {
                        // Selecting `candidate` forces all other items in its AMO clique to zero.
                        val filtered = gubMinWeight(
                            positions, coefficients, weights, groupOf, rhsInt, excludeGroup = candGroup, work,
                        )
                        maxValueUnder(filtered, cap)
                    } else {
                        maxValueUnder(minWeight, cap)
                    }
                    val alpha = rhs - best
                    if (alpha > 0L) {
                        positions.add(candidate)
                        coefficients.add(alpha)
                        groupCount.put(candGroup, groupCount.getOrDefault(candGroup, 0) + 1)
                        if (sharesGroup) {
                            minWeight = gubMinWeight(
                                positions, coefficients, weights, groupOf, rhsInt, excludeGroup = -1, work,
                            )
                        } else {
                            updateMinWeightSingleton(minWeight, weights[candidate], alpha.toInt(), work)
                        }
                    }
                }
            }
        }
        return LiftedCover(positions, coefficients, rhs, minWeight)
    }

    // Value-indexed GUB DP: `dp[v]` is a lower bound on the minimum total weight needed to achieve lifted value `>= v`
    // (capped at `rhs`), taking at most one item per clique group and omitting `excludeGroup` when `>= 0`.
    @Suppress("LongParameterList")
    private fun gubMinWeight(
        lifted: IntArrayList,
        coeff: LongArrayList,
        weights: LongArray,
        groupOf: IntArray,
        rhs: Int,
        excludeGroup: Int,
        work: SeparationWork,
    ): LongArray {
        work.visit(lifted.size.toLong() + rhs + 1L)
        val byGroup = MutableIntObjectMap<IntArrayList>()
        for (t in 0 until lifted.size) {
            val g = groupOf[lifted[t]]
            if (g != excludeGroup) byGroup.getOrPut(g) { IntArrayList() }.add(t)
        }
        val dp = LongArray(rhs + 1) { Long.MAX_VALUE }
        dp[0] = 0L
        val next = LongArray(rhs + 1)
        byGroup.forEach { _, idxs ->
            work.visit(rhs + 1)
            dp.copyInto(next)
            idxs.forEach { t ->
                val w = weights[lifted[t]]
                val v = minOf(coeff[t], rhs.toLong()).toInt()
                if (v <= 0) return@forEach
                work.visit(rhs + 1)
                for (cur in 0..rhs) {
                    val base = dp[cur]
                    if (base == Long.MAX_VALUE) continue
                    val target = minOf(rhs, cur + v)
                    val cand = saturatedAdd(base, w)
                    if (cand < next[target]) next[target] = cand
                }
            }
            next.copyInto(dp)
        }
        propagateMinWeightSuffix(dp)
        return dp
    }

    // Folds one fresh-clique binary item `(weight, value)` into `dp` in O(rhs).
    private fun updateMinWeightSingleton(dp: LongArray, weight: Long, value: Int, work: SeparationWork) {
        val rhs = dp.size - 1
        val v = minOf(value, rhs)
        if (v <= 0) return
        work.visit(rhs + 1)
        for (cur in rhs downTo 0) {
            val base = dp[cur]
            if (base == Long.MAX_VALUE) continue
            val target = minOf(rhs, cur + v)
            val cand = saturatedAdd(base, weight)
            if (cand < dp[target]) dp[target] = cand
        }
        propagateMinWeightSuffix(dp)
    }

    // Folds one bounded general integer item `y_j ∈ {0..maxT}` with weight `w` and lifted coeff `alpha` into `dp` as a
    // single GUB group of choices `t ∈ 1..maxT` so sequential lifting of further general terms stays sound.
    private fun updateMinWeightGroup(dp: LongArray, w: Long, alpha: Long, maxT: Int, work: SeparationWork) {
        val rhs = dp.size - 1
        val next = dp.copyOf()
        work.visit((rhs + 1).toLong() * maxT)
        for (t in 1..maxT) {
            val wt = mulExact(t.toLong(), w)
            val vt = minOf(mulExact(t.toLong(), alpha), rhs.toLong()).toInt()
            if (vt <= 0) continue
            for (cur in 0..rhs) {
                val base = dp[cur]
                if (base == Long.MAX_VALUE) continue
                val target = minOf(rhs, cur + vt)
                val cand = saturatedAdd(base, wt)
                if (cand < next[target]) next[target] = cand
            }
        }
        next.copyInto(dp)
        propagateMinWeightSuffix(dp)
    }

}

private fun propagateMinWeightSuffix(dp: LongArray) {
    for (v in dp.size - 2 downTo 0) {
        if (dp[v + 1] < dp[v]) dp[v] = dp[v + 1]
    }
}

// Largest `v in 0..rhs` with `minWeight[v] <= cap` (monotone non-decreasing array -> binary search).
private fun maxValueUnder(minWeight: LongArray, cap: Long): Long {
    if (cap < 0L) return 0L
    var lo = 0
    var hi = minWeight.size - 1
    while (lo < hi) {
        val mid = (lo + hi + 1) ushr 1
        if (minWeight[mid] <= cap) lo = mid else hi = mid - 1
    }
    return lo.toLong()
}

private fun fractionality(value: Double): Double {
    val f = value - floor(value)
    return minOf(f, 1.0 - f)
}

private fun containsLong(list: LongArrayList, target: Long): Boolean {
    for (i in 0 until list.size) if (list[i] == target) return true
    return false
}

private fun gcdLong(a: Long, b: Long): Long {
    var x = abs(a)
    var y = abs(b)
    while (y != 0L) {
        val r = x % y
        x = y
        y = r
    }
    return x
}
