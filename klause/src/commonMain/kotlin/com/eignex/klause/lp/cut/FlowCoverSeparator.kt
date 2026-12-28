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
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor

// `FlowCover` cuts over the integer-coefficient linear factors of the problem, globally valid.
internal class FlowCoverSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.FLOW_COVER

    override fun separate(ctx: CutContext): List<Cut> {
        val problem = ctx.problem
        val rel = ctx.relaxation
        val realColOf = buildRealColOf(problem.numRealVars, rel.colRealId, rel.colRealSign)
        val vubByFlowCol = HashMap<Int, VariableUpperBound<Long>>()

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
        vubByFlowCol: MutableMap<Int, VariableUpperBound<Long>>,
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
        vubByFlowCol: MutableMap<Int, VariableUpperBound<Long>>,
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
        vubByFlowCol.keepTightest(flow.col, VariableUpperBound(ind.col, cap, complemented), LongFlowArithmetic)
    }

    private fun separateFactorRow(
        ctx: CutContext,
        f: Linear,
        flip: Boolean,
        realColOf: IntArray,
        vubByFlowCol: Map<Int, VariableUpperBound<Long>>,
    ): Cut? = try {
        val problem = ctx.problem
        val rel = ctx.relaxation
        val (terms, b) = extractTermsAndBound(f, flip, problem, rel.intColOf, rel.boolColOf, realColOf) ?: return null
        if (terms.size < 2 || b < 0L) return null

        val cover = FlowCover(LongFlowArithmetic, ctx::primalOf)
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
            if (!nonNegative || !cover.add(term.col, term.coeff, term.isBinary, vubByFlowCol[term.col])) return null
        }
        val coeffByCol = MutableIntLongMap()
        val rhs = cover.separate(b, b) { col, value ->
            coeffByCol.put(col, addExact(coeffByCol.getOrDefault(col, 0L), value))
        }?.rhs ?: return null
        val row = SparseLongRow.of(coeffByCol)
        if (row.size == 0) return null
        var activity = 0.0
        for (index in 0 until row.size) {
            activity += row.coefficientAt(index) * ctx.primalOf(row.columnAt(index))
        }
        if (activity <= rhs + cutViolationTolerance(ctx.feasibilityTolerance)) return null

        Cut(row, Relation.LE, rhs, global = true, family = CutFamily.FLOW_COVER)
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun exactLongOrNull(value: Double): Long? {
        if (!value.isFinite() || value != floor(value) || abs(value) >= TWO_POW_63) return null
        return value.toLong()
    }
}
