package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.lp.statesBinary
import com.eignex.klause.lp.statesLowerBoundAtLeast
import com.eignex.klause.lp.statesUpperBound
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.TWO_POW_63
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.max
import kotlin.math.min

// Single-node flow-cover cuts (Padberg, Van Roy and Wolsey, "Valid linear inequalities for fixed charge
// problems", Oper. Res. 1985, https://doi.org/10.1287/opre.33.4.842) over integer or continuous fixed-charge
// capacity rows `Σ_{j∈N⁺} aⱼyⱼ − Σ_{j∈N⁻} aⱼyⱼ ≤ b` with variable upper bounds `yⱼ ≤ uⱼ·xⱼ` (or implicit 0/1
// knapsack flows `yⱼ = wⱼ·xⱼ`). For a minimal cover `C⁺ ⊆ N⁺` with excess `λ = Σ_{C⁺} capⱼ − b > 0` and
// selected outflows `L⁻ ⊆ N⁻`, `Σ_{C⁺} aⱼyⱼ + Σ_{C⁺} (capⱼ − λ)⁺(1 − xⱼ) ≤ b + Σ_{L⁻} min(capⱼ, λ)xⱼ +
// Σ_{R⁻} aⱼyⱼ` holds at every feasible point.
internal class FlowCoverSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.FLOW_COVER

    private class Arc(
        val flowCol: Int,
        val flowCoeff: Long,
        val indicatorCol: Int,
        val cap: Long,
        val complementedIndicator: Boolean = false,
    )

    private class Outflow(
        val flowCol: Int,
        val flowCoeff: Long,
        val indicatorCol: Int,
        val cap: Long,
        val complementedIndicator: Boolean = false,
    )

    private class VubInfo(val indicatorCol: Int, val cap: Long, val complemented: Boolean)

    override fun separate(ctx: CutContext): List<Cut> {
        val problem = ctx.problem
        val rel = ctx.relaxation
        val realColOf = buildRealColOf(problem.numRealVars, rel.colRealId, rel.colRealSign)
        val vubByFlowCol = HashMap<Int, VubInfo>()

        // 1. Collect variable upper bounds `a·y - u·x <= 0` (or complemented `a·y + u·x <= u`) over integer or
        // continuous flows `y >= 0` and binary integer/Boolean indicators `x ∈ {0, 1}`.
        for (f in problem.factors) {
            if (f !is Linear || !f.isUnconditional || !f.isSingleComparison || f.strict) continue
            if (f.size != 2) continue
            if (f.op == LinearOp.LE || f.op == LinearOp.EQ) {
                extractVub(f, flip = false, problem, rel.intColOf, rel.boolColOf, realColOf, vubByFlowCol)
            }
            if (f.op == LinearOp.GE || f.op == LinearOp.EQ) {
                extractVub(f, flip = true, problem, rel.intColOf, rel.boolColOf, realColOf, vubByFlowCol)
            }
        }

        val cuts = ArrayList<Cut>()
        for (f in problem.factors) {
            if (f !is Linear || !f.isUnconditional || !f.isSingleComparison || f.strict || f.size < 2) continue
            if (f.op == LinearOp.LE || f.op == LinearOp.EQ) {
                separateFactorRow(ctx, f, flip = false, realColOf, vubByFlowCol)?.let(cuts::add)
            }
            if (f.op == LinearOp.GE || f.op == LinearOp.EQ) {
                separateFactorRow(ctx, f, flip = true, realColOf, vubByFlowCol)?.let(cuts::add)
            }
        }
        return cuts
    }

    private fun buildRealColOf(numReals: Int, colRealId: IntArray, colRealSign: IntArray): IntArray {
        val map = IntArray(numReals) { -1 }
        for (col in colRealId.indices) {
            val r = colRealId[col]
            if (r !in 0 until numReals) continue
            if (colRealSign[col] == 1 && map[r] == -1) {
                map[r] = col
            } else {
                map[r] = -2
            }
        }
        return map
    }

    private data class LinearTerm(
        val col: Int,
        val coeff: Long,
        val isBool: Boolean,
        val isReal: Boolean,
        val isBinary: Boolean,
        val varId: Int,
    )

    private fun extractTermsAndBound(
        f: Linear,
        flip: Boolean,
        problem: Problem,
        intColOf: IntArray,
        boolColOf: IntArray,
        realColOf: IntArray,
    ): Pair<List<LinearTerm>, Long>? = try {
        val intConst = f.integerConstants
        val realConst = f.realConstants
        val rawBound: Long = when {
            intConst != null -> intConst.bound
            realConst != null -> exactLongOrNull(realConst.bound) ?: return null
            else -> return null
        }
        var b = if (flip) subExact(0L, rawBound) else rawBound
        val nBool = f.boolLits.size
        val nInt = f.vars.size
        val nReal = f.realVars.size
        val terms = ArrayList<LinearTerm>(nBool + nInt + nReal)
        for (k in 0 until f.size) {
            val rawC: Long = when {
                intConst != null -> intConst.coeff(k)
                realConst != null -> {
                    val value = realConst.coefficientsAt(k).at(realConst.localIndex(k))
                    exactLongOrNull(value) ?: return null
                }
                else -> return null
            }
            val c = if (flip) subExact(0L, rawC) else rawC
            if (c == 0L) continue
            when {
                k < nBool -> {
                    val lit = f.boolLits[k]
                    val bv = Lit.variable(lit)
                    val col = boolColOf.getOrElse(bv) { -1 }
                    if (col < 0) return null
                    val pos = Lit.isPositive(lit)
                    // Normalize negated literal `c * (1 - x) = c - c * x` by keeping `(col, c, isBoolNegated)` cleanly.
                    if (pos) {
                        terms.add(LinearTerm(col, c, isBool = true, isReal = false, isBinary = true, bv))
                    } else {
                        b = subExact(b, c)
                        terms.add(LinearTerm(col, subExact(0L, c), isBool = true, isReal = false, isBinary = true, bv))
                    }
                }
                k < nBool + nInt -> {
                    val iv = f.vars[k - nBool]
                    val col = intColOf.getOrElse(iv) { -1 }
                    if (col < 0) return null
                    terms.add(
                        LinearTerm(col, c, isBool = false, isReal = false, isBinary = problem.statesBinary(iv), iv),
                    )
                }
                else -> {
                    val rv = f.realVars[k - nBool - nInt]
                    val col = realColOf.getOrElse(rv) { -1 }
                    if (col < 0) return null
                    terms.add(LinearTerm(col, c, isBool = false, isReal = true, isBinary = false, rv))
                }
            }
        }
        terms to b
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun extractVub(
        f: Linear,
        flip: Boolean,
        problem: Problem,
        intColOf: IntArray,
        boolColOf: IntArray,
        realColOf: IntArray,
        vubByFlowCol: MutableMap<Int, VubInfo>,
    ) {
        val (terms, b) = extractTermsAndBound(f, flip, problem, intColOf, boolColOf, realColOf) ?: return
        if (terms.size != 2) return
        tryRecordVub(terms[0], terms[1], b, problem, vubByFlowCol)
        tryRecordVub(terms[1], terms[0], b, problem, vubByFlowCol)
    }

    private fun tryRecordVub(
        flow: LinearTerm,
        ind: LinearTerm,
        b: Long,
        problem: Problem,
        vubByFlowCol: MutableMap<Int, VubInfo>,
    ) {
        if (!ind.isBinary || flow.coeff <= 0L) return
        // Either `a*y - u*x <= 0` (`ind.coeff < 0`, `b == 0`) or `a*y + u*x <= u` (`ind.coeff > 0`, `b == ind.coeff`).
        val complemented: Boolean
        val rawU: Long
        if (ind.coeff < 0L && b == 0L && ind.coeff != Long.MIN_VALUE) {
            complemented = false
            rawU = -ind.coeff
        } else if (ind.coeff > 0L && b == ind.coeff) {
            complemented = true
            rawU = ind.coeff
        } else {
            return
        }
        if (rawU % flow.coeff != 0L) return
        val u = rawU / flow.coeff
        if (u <= 0L) return
        val cap = when {
            flow.isBool -> minOf(u, 1L)
            flow.isReal -> {
                val lo = problem.realLower.getOrElse(flow.varId) { Double.NEGATIVE_INFINITY }
                if (!lo.isFinite() || lo < 0.0) return
                val hi = problem.realUpper.getOrElse(flow.varId) { Double.POSITIVE_INFINITY }
                if (hi.isFinite()) {
                    // Use ceil(hi) so a fractional upper bound on a continuous flow never understates capacity.
                    val hiLong = exactLongOrNull(ceil(hi))
                    if (hiLong != null) minOf(u, hiLong) else u
                } else {
                    u
                }
            }
            else -> {
                // A root-box ceiling on an integer flow the model leaves open above bounds the search, not the model.
                if (!problem.statesUpperBound(flow.varId)) return
                // A flow free to run negative lets untaken arcs absorb capacity slack.
                if (!problem.statesLowerBoundAtLeast(flow.varId, 0L)) return
                minOf(u, problem.rootDomainOf(flow.varId).max)
            }
        }
        if (cap <= 0L) return
        val existing = vubByFlowCol[flow.col]
        if (existing == null || cap < existing.cap) {
            vubByFlowCol[flow.col] = VubInfo(ind.col, cap, complemented)
        }
    }

    private fun separateFactorRow(
        ctx: CutContext,
        f: Linear,
        flip: Boolean,
        realColOf: IntArray,
        vubByFlowCol: Map<Int, VubInfo>,
    ): Cut? = try {
        val problem = ctx.problem
        val rel = ctx.relaxation
        val (terms, b) = extractTermsAndBound(f, flip, problem, rel.intColOf, rel.boolColOf, realColOf) ?: return null
        if (terms.size < 2 || b < 0L) return null

        val inflows = ArrayList<Arc>()
        val outflows = ArrayList<Outflow>()
        for (term in terms) {
            // Every variable in the capacity row must be nonnegative so untaken arcs cannot absorb slack.
            val nonNegative = when {
                term.isBool -> true
                term.isReal -> {
                    val lo = problem.realLower.getOrElse(term.varId) { Double.NEGATIVE_INFINITY }
                    lo.isFinite() && lo >= 0.0
                }
                else -> term.isBinary || problem.statesLowerBoundAtLeast(term.varId, 0L)
            }
            if (!nonNegative) return null

            val vub = vubByFlowCol[term.col]
            if (term.coeff > 0L) {
                val arc = when {
                    vub != null -> Arc(
                        flowCol = term.col,
                        flowCoeff = term.coeff,
                        indicatorCol = vub.indicatorCol,
                        cap = mulExact(term.coeff, vub.cap),
                        complementedIndicator = vub.complemented,
                    )
                    term.isBinary -> Arc(
                        flowCol = term.col,
                        flowCoeff = term.coeff,
                        indicatorCol = term.col,
                        cap = term.coeff,
                    )
                    else -> return null
                }
                inflows.add(arc)
            } else {
                val posCoeff = subExact(0L, term.coeff)
                val out = when {
                    vub != null -> Outflow(
                        flowCol = term.col,
                        flowCoeff = posCoeff,
                        indicatorCol = vub.indicatorCol,
                        cap = mulExact(posCoeff, vub.cap),
                        complementedIndicator = vub.complemented,
                    )
                    term.isBinary -> Outflow(
                        flowCol = term.col,
                        flowCoeff = posCoeff,
                        indicatorCol = term.col,
                        cap = posCoeff,
                    )
                    else -> Outflow(
                        flowCol = term.col,
                        flowCoeff = posCoeff,
                        indicatorCol = -1,
                        cap = Long.MAX_VALUE,
                    )
                }
                outflows.add(out)
            }
        }
        if (inflows.size < 2 && (inflows.isEmpty() || outflows.isEmpty())) return null
        separateCover(ctx, inflows, outflows, b)
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun indicatorVal(ctx: CutContext, col: Int, complemented: Boolean): Double {
        val v = ctx.primalOf(col)
        return if (complemented) 1.0 - v else v
    }

    private fun separateCover(ctx: CutContext, inflows: List<Arc>, outflows: List<Outflow>, b: Long): Cut? = try {
        if (b < 0L) return null
        // Greedy cover: open the inflows the LP favours (largest indicator value) until capacity exceeds b.
        val byOpen = inflows.sortedByDescending { indicatorVal(ctx, it.indicatorCol, it.complementedIndicator) }
        val cover = ArrayList<Arc>()
        var capSum = 0L
        for (arc in byOpen) {
            cover.add(arc)
            capSum = addExact(capSum, arc.cap)
            if (capSum > b) break
        }
        if (capSum <= b) return null
        // Minimize the cover by dropping smallest-capacity members while still exceeding b so every member
        // satisfies cap_j >= lambda (required for tightness and soundness with outflows).
        val byLightest = cover.sortedBy { it.cap }
        val kept = ArrayList<Arc>(cover.size)
        for (arc in byLightest) {
            if (capSum - arc.cap > b) {
                capSum -= arc.cap
            } else {
                kept.add(arc)
            }
        }
        val lambda = subExact(capSum, b)
        if (lambda <= 0L) return null

        val coeffByCol = MutableIntLongMap()
        var rhs = b
        for (arc in kept) {
            coeffByCol.put(arc.flowCol, addExact(coeffByCol.getOrDefault(arc.flowCol, 0L), arc.flowCoeff))
            val m = max(0L, subExact(arc.cap, lambda))
            if (m != 0L) {
                if (arc.complementedIndicator) {
                    // m * (1 - (1 - x)) = m * x
                    coeffByCol.put(arc.indicatorCol, addExact(coeffByCol.getOrDefault(arc.indicatorCol, 0L), m))
                } else {
                    // m * (1 - x) = m - m * x
                    coeffByCol.put(arc.indicatorCol, subExact(coeffByCol.getOrDefault(arc.indicatorCol, 0L), m))
                    rhs = subExact(rhs, m)
                }
            }
        }
        for (out in outflows) {
            // Choose the tighter of `-min(cap, lambda) * x` (VUB) vs `-flowCoeff * y` at the LP point.
            val vubCoeff = if (out.indicatorCol >= 0) min(out.cap, lambda) else -1L
            val useVub = out.indicatorCol >= 0 && vubCoeff > 0L &&
                vubCoeff.toDouble() * indicatorVal(ctx, out.indicatorCol, out.complementedIndicator) <
                out.flowCoeff.toDouble() * ctx.primalOf(out.flowCol)
            if (useVub) {
                if (out.complementedIndicator) {
                    // -vubCoeff * (1 - x) = -vubCoeff + vubCoeff * x
                    coeffByCol.put(out.indicatorCol, addExact(coeffByCol.getOrDefault(out.indicatorCol, 0L), vubCoeff))
                    rhs = addExact(rhs, vubCoeff)
                } else {
                    coeffByCol.put(out.indicatorCol, subExact(coeffByCol.getOrDefault(out.indicatorCol, 0L), vubCoeff))
                }
            } else {
                coeffByCol.put(out.flowCol, subExact(coeffByCol.getOrDefault(out.flowCol, 0L), out.flowCoeff))
            }
        }
        val terms = SparseLongRow.of(coeffByCol)
        if (terms.size == 0) return null
        var activity = 0.0
        for (index in 0 until terms.size) {
            activity += terms.coefficientAt(index) * ctx.primalOf(terms.columnAt(index))
        }
        if (activity <= rhs + cutViolationTolerance(ctx.feasibilityTolerance)) return null

        Cut(terms, Relation.LE, rhs, global = true, family = CutFamily.FLOW_COVER)
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun exactLongOrNull(value: Double): Long? {
        if (!value.isFinite() || value != floor(value) || abs(value) >= TWO_POW_63) return null
        return value.toLong()
    }
}
