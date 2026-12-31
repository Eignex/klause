package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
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
                val row: LinearRow = when (factor) {
                    is Linear -> {
                        if (factor.vars.size < 2 || factor.plainIntegerConstants == null) continue
                        factor
                    }
                    is PseudoBoolean -> {
                        if (factor.size < 2 || !permitsLongPseudoBoolean(factor.constants, work::visit)) continue
                        factor
                    }
                    else -> continue
                }
                if (row.relation == LinearOp.LE || row.relation == LinearOp.EQ) {
                    separateRow(ctx, conflict, work, row, flip = false, cuts)
                }
                if (row.relation == LinearOp.GE || row.relation == LinearOp.EQ) {
                    separateRow(ctx, conflict, work, row, flip = true, cuts)
                }
            }
        }
    }

    // Positive weights on y = x - lo or y = hi - x. Boolean literals have implicit seats and unit spans.
    private class NormalizedRow(size: Int, var b: Long, integer: Boolean) {
        val cols = IntArray(size)
        val complemented = BooleanArray(size)
        val seats = if (integer) LongArray(size) else emptyLongArray()
        val spans = if (integer) LongArray(size) else emptyLongArray()
        val weights = LongArray(size)
        val ystar = DoubleArray(size)
        val literals = IntArray(size)
        var count = 0
        var binaryCount = 0
        var hasBoundedGeneral = false
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun normalize(ctx: CutContext, row: LinearRow, flip: Boolean): NormalizedRow? {
        val integer = row is Linear
        val terms = if (integer) row.vars else (row as PseudoBoolean).literals
        val constants = row.constants as IntegerConstants
        val norm = NormalizedRow(terms.size, if (flip) subExact(0L, constants.bound) else constants.bound, integer)
        var nextSynthKey = Int.MAX_VALUE
        for (i in terms.indices) {
            val raw = constants.coeff(i)
            if (raw == 0L) continue
            val signed = if (flip) subExact(0L, raw) else raw
            val weight = if (signed < 0L) subExact(0L, signed) else signed
            val pos = norm.count
            val col: Int
            val seat: Long
            val complemented: Boolean
            if (integer) {
                val v = terms[i]
                col = ctx.relaxation.intColOf[v]
                if (col < 0) return null
                complemented = signed < 0L
                val hasLo = ctx.statesLowerBound(v)
                val hasHi = ctx.statesUpperBound(v)
                if (complemented && !hasHi) return null
                if (!complemented && !hasLo) return null
                val dom = ctx.rootDomain(v)
                seat = if (complemented) dom.max else dom.min
                val span = if (hasLo && hasHi) subExact(dom.max, dom.min) else -1L
                if (span < -1L) return null
                val shift = mulExact(weight, seat)
                norm.b = if (complemented) addExact(norm.b, shift) else subExact(norm.b, shift)
                if (span == 0L) continue
                norm.seats[pos] = seat
                norm.spans[pos] = span
                if (span == 1L) {
                    // A shifted binary has no conflict-graph entry and needs a singleton clique.
                    norm.literals[pos] = if (dom.min == 0L) {
                        ConflictGraph.intLiteralKey(v, complemented)
                    } else {
                        nextSynthKey--
                    }
                    norm.binaryCount++
                } else if (span > 1L) {
                    norm.hasBoundedGeneral = true
                }
            } else {
                val lit = terms[i]
                val v = Lit.variable(lit)
                col = ctx.relaxation.boolColOf[v]
                if (col < 0) return null
                if (signed < 0L) norm.b = addExact(norm.b, weight)
                complemented = !Lit.isPositive(lit) != (signed < 0L)
                seat = if (complemented) 1L else 0L
                norm.literals[pos] = Lit.make(v, !complemented)
                norm.binaryCount++
            }
            norm.cols[pos] = col
            norm.complemented[pos] = complemented
            norm.weights[pos] = weight
            val p = ctx.primalOf(col)
            norm.ystar[pos] = if (complemented) seat.toDouble() - p else p - seat.toDouble()
            norm.count++
        }
        return norm.takeIf { it.count >= 2 && it.b >= 0L }
    }

    @Suppress("LongParameterList")
    private fun separateRow(
        ctx: CutContext,
        conflict: ConflictGraph,
        work: SeparationWork,
        row: LinearRow,
        flip: Boolean,
        cuts: MutableList<Cut>,
    ) {
        try {
            work.visit(row.size)
            val norm = normalize(ctx, row, flip) ?: return
            val binary = if (norm.binaryCount >= 2) separateBinaryCover(ctx, conflict, work, norm) else null
            if (binary != null) cuts.add(binary)
            if (norm.hasBoundedGeneral) {
                separateGeneralizedIntegerCover(ctx, work, norm, binary != null)?.let(cuts::add)
            }
        } catch (_: CheckedLongOverflowException) {
            return
        }
    }

    // Drop nonnegative general terms for the binary cover, then lift them sequentially into the same DP.
    @Suppress("ReturnCount")
    private fun separateBinaryCover(
        ctx: CutContext,
        conflict: ConflictGraph,
        work: SeparationWork,
        norm: NormalizedRow,
    ): Cut? {
        val n = norm.binaryCount
        // Only a mixed row needs a map from the binary projection back to the source positions.
        val positions = if (n == norm.count) null else IntArray(norm.count)
        if (positions != null) {
            var binary = 0
            var general = n
            for (i in 0 until norm.count) {
                if (norm.spans[i] == 1L) positions[binary++] = i else positions[general++] = i
            }
        }
        val weights = if (n == norm.weights.size) norm.weights else LongArray(n) {
            norm.weights[positions?.get(it) ?: it]
        }
        val point = if (positions == null) norm.ystar else DoubleArray(n) { norm.ystar[positions[it]] }
        val lifted = liftedCoverWithDp(weights, norm.b, point, ctx.tuning.maxCoverLiftCapacity, work) {
            val literals = if (n == norm.literals.size) norm.literals else IntArray(n) {
                norm.literals[positions?.get(it) ?: it]
            }
            conflict.cliquePartition(literals)
        } ?: return null
        if (positions != null) {
            for (t in 0 until lifted.size) lifted.positions[t] = positions[lifted.positions[t]]
            liftGeneralTerms(norm, positions, lifted, work)
        }
        if (lifted.activity(norm.ystar) <= lifted.rhs + cutViolationTolerance(ctx.feasibilityTolerance)) return null
        return unshiftNormalizedCut(norm, lifted.positions, lifted.coefficients, lifted.rhs, work)
    }

    private fun liftGeneralTerms(
        norm: NormalizedRow,
        positions: IntArray,
        lifted: LiftedCover,
        work: SeparationWork,
    ) {
        val minWeight = lifted.minWeight ?: return
        val rhs = lifted.rhs
        val start = norm.binaryCount
        val order = argsortBy(norm.count - start) { left, right ->
            norm.weights[positions[start + right]].compareTo(norm.weights[positions[start + left]])
        }
        for (pos in order) {
            work.visit()
            val i = positions[start + pos]
            val weight = norm.weights[i]
            val maxByCap = norm.b / weight
            val span = norm.spans[i]
            val maxT = if (span > 0L) minOf(span, maxByCap) else maxByCap
            // A feasible value above rhs forces a zero coefficient. A fixed zero permits the full rhs.
            if (maxT > rhs) continue
            var alpha = rhs
            for (t in 1L..maxT) {
                val best = maxValueUnder(minWeight, norm.b - t * weight)
                alpha = minOf(alpha, (rhs - best) / t)
                if (alpha <= 0L) break
            }
            if (alpha <= 0L) continue
            lifted.positions.add(i)
            lifted.coefficients.add(alpha)
            if (maxT > 0L) updateMinWeightGroup(minWeight, weight, alpha, maxT.toInt(), work)
        }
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
        val termMax = LongArray(m) { pos ->
            val i = bounded[pos]
            mulExact(norm.weights[i], norm.spans[i])
        }
        val cover = minimalCover(termMax, norm.b, fill, work) ?: return null
        val coverCount = cover.size
        val cOrig = IntArray(coverCount)
        val cWeights = LongArray(coverCount)
        val cSpans = LongArray(coverCount)
        val cBarY = DoubleArray(coverCount)
        var hasNonBinary = false
        var maxWeight = 0L
        var ci = 0
        for (pos in 0 until m) {
            if (!cover.members[pos]) continue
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
        val lambda = subExact(cover.weight, norm.b)
        if (lambda <= 0L || maxWeight <= 0L) return null

        // Try `maxWeight`, then all distinct cover weights ordered by fractionality (ties by weight), funding each
        // divisor trial from `SeparationWork` rather than a fixed divisor cap.
        val divisors = LongArrayList(coverCount)
        val seenDivisors = LongHashSet(coverCount)
        divisors.add(maxWeight)
        seenDivisors.add(maxWeight)
        val fracOrder = argsortBy(coverCount) { left, right ->
            val cmp = fractionality(cBarY[right]).compareTo(fractionality(cBarY[left]))
            if (cmp != 0) cmp else cWeights[right].compareTo(cWeights[left])
        }
        for (idx in fracOrder) {
            val d = cWeights[idx]
            if (seenDivisors.add(d)) divisors.add(d)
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
            val seat = when {
                norm.seats.isNotEmpty() -> norm.seats[i]
                norm.complemented[i] -> 1L
                else -> 0L
            }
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

    private class MinimalCover(val members: BooleanArray, val size: Int, val weight: Long)

    private fun minimalCover(weights: LongArray, b: Long, fill: DoubleArray, work: SeparationWork): MinimalCover? {
        val order = argsortBy(weights.size) { left, right -> fill[right].compareTo(fill[left]) }
        val members = BooleanArray(weights.size)
        var size = 0
        var weight = 0L
        for (i in order) {
            members[i] = true
            size++
            weight = addExact(weight, weights[i])
            if (weight > b) break
        }
        if (weight <= b) return null
        // Reuse the fill order for the selected columns in row order, so equal weights break ties as in the row.
        var next = 0
        for (i in members.indices) if (members[i]) order[next++] = i
        work.visit(size.toLong() * searchCost(size))
        val lightest = argsortBy(size) { left, right -> weights[order[left]].compareTo(weights[order[right]]) }
        for (position in lightest) {
            val i = order[position]
            if (weight - weights[i] > b) {
                members[i] = false
                size--
                weight -= weights[i]
            }
        }
        return MinimalCover(members, size, weight)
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
        val cover = minimalCover(weights, b, xstar, work) ?: return null
        val inCover = cover.members
        val coverCount = cover.size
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
            var dp = gubMinWeight(positions, coefficients, weights, groupOf, rhsInt, excludeGroup = -1, work)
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
                val best = when {
                    cap < 0L -> 0L
                    sharesGroup -> {
                        // Selecting `candidate` forces all other items in its AMO clique to zero.
                        val filtered = gubMinWeight(
                            positions, coefficients, weights, groupOf, rhsInt, excludeGroup = candGroup, work,
                        )
                        maxValueUnder(filtered, cap)
                    }
                    else -> maxValueUnder(dp, cap)
                }
                val alpha = rhs - best
                if (alpha <= 0L) continue
                positions.add(candidate)
                coefficients.add(alpha)
                groupCount.put(candGroup, groupCount.getOrDefault(candGroup, 0) + 1)
                if (sharesGroup) {
                    dp = gubMinWeight(positions, coefficients, weights, groupOf, rhsInt, excludeGroup = -1, work)
                } else {
                    updateMinWeightSingleton(dp, weights[candidate], alpha.toInt(), work)
                }
            }
            minWeight = dp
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
                relaxChoice(dp, next, w, v)
            }
            next.copyInto(dp)
        }
        propagateMinWeightSuffix(dp)
        return dp
    }

    // Descending order lets a singleton update in place without selecting the same item twice.
    private fun relaxChoice(dp: LongArray, next: LongArray, weight: Long, value: Int) {
        val rhs = dp.lastIndex
        for (cur in rhs downTo 0) {
            val base = dp[cur]
            if (base == Long.MAX_VALUE) continue
            val target = minOf(rhs, cur + value)
            val candidate = saturatedAdd(base, weight)
            if (candidate < next[target]) next[target] = candidate
        }
    }

    // Folds one fresh-clique binary item `(weight, value)` into `dp` in O(rhs).
    private fun updateMinWeightSingleton(dp: LongArray, weight: Long, value: Int, work: SeparationWork) {
        val rhs = dp.size - 1
        val v = minOf(value, rhs)
        if (v <= 0) return
        work.visit(rhs + 1)
        relaxChoice(dp, dp, weight, v)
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
            relaxChoice(dp, next, wt, vt)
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
