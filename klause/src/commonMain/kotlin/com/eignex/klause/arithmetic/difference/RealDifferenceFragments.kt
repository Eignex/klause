package com.eignex.klause.arithmetic.difference

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

@Suppress("ReturnCount", "LongParameterList")
internal fun realDifferenceFragmentOf(
    factors: Array<Factor>,
    numRealVars: Int,
    realLower: DoubleArray,
    realUpper: DoubleArray,
    complete: Boolean = false,
    stop: ExecutionControl = ExecutionControl.Never,
): RealDifferenceFragment? {
    if (numRealVars == 0) return null
    val zero = RealDifferenceFragment.ZERO
    val edges = ArrayList<RealDifferenceEdge>()
    val disequalities = ArrayList<RealDifferenceDisequality>()
    for (factor in factors) {
        if (stop.stoppedAfter()) return null
        if (complete && factor.variables.reals.isEmpty()) continue
        val beforeEdges = edges.size
        val beforeDisequalities = disequalities.size
        val covered = appendFactorRealDifferenceEdges(factor, edges, disequalities, stop)
        if (complete && (!covered || (edges.size == beforeEdges && disequalities.size == beforeDisequalities))) {
            return null
        }
    }
    if (edges.isEmpty() && disequalities.isEmpty()) return null
    val mentioned = IntHashSet()
    for (edge in edges) {
        if (stop.stoppedAfter()) return null
        if (edge.source != zero) mentioned.add(edge.source)
        if (edge.target != zero) mentioned.add(edge.target)
    }
    for (disequality in disequalities) {
        if (stop.stoppedAfter()) return null
        if (disequality.source != zero) mentioned.add(disequality.source)
        if (disequality.target != zero) mentioned.add(disequality.target)
    }
    for (variable in 0 until numRealVars) {
        if (stop.stoppedAfter()) return null
        val lo = realLower[variable]
        val hi = realUpper[variable]
        if (lo.isNaN() || hi.isNaN()) return null
        val contradictory = lo.isFinite() && hi.isFinite() && lo > hi
        if (!contradictory && variable !in mentioned) continue
        if (hi.isFinite()) {
            val upper = BigFraction.ofDouble(hi) ?: return null
            edges.add(RealDifferenceEdge(zero, variable, upper, strict = false, domainBound = true))
        }
        if (lo.isFinite()) {
            val lower = BigFraction.ofDouble(lo) ?: return null
            edges.add(RealDifferenceEdge(variable, zero, lower.negated(), strict = false, domainBound = true))
        }
    }
    return if (stop.stoppedAfter((edges.size + disequalities.size).toLong() * 4L)) {
        null
    } else {
        RealDifferenceFragment(edges, disequalities)
    }
}

internal fun hasCompleteRealDifferenceCoverage(factors: Array<Factor>): Boolean {
    val edgeScratch = ArrayList<RealDifferenceEdge>(2)
    val diseqScratch = ArrayList<RealDifferenceDisequality>(1)
    for (factor in factors) {
        if (factor.variables.reals.isEmpty()) continue
        edgeScratch.clear()
        diseqScratch.clear()
        if (!appendFactorRealDifferenceEdges(factor, edgeScratch, diseqScratch) ||
            (edgeScratch.isEmpty() && diseqScratch.isEmpty())
        ) {
            return false
        }
    }
    return true
}

@Suppress("ReturnCount")
private fun appendFactorRealDifferenceEdges(
    factor: Factor,
    edges: MutableList<RealDifferenceEdge>,
    disequalities: MutableList<RealDifferenceDisequality>,
    stop: ExecutionControl = ExecutionControl.Never,
): Boolean {
    var complete = factor.linearForm is LinearForm.Conjunction
    for (row in factor.impliedLinearRows) {
        if (stop.stoppedAfter(row.size + 1L)) return false
        val extracted = extractRealDifferenceRow(row)
        if (extracted == null) {
            complete = false
            continue
        }
        val guard = if (row.activator == LinearRow.ALWAYS) RealDifferenceEdge.ALWAYS else Lit.make(row.activator, true)
        val forward = appendRealDifferenceEdges(
            extracted.vars,
            extracted.coeffs::get,
            row.relation,
            extracted.bound,
            row.strict,
            RealDifferenceFragment.ZERO,
            guard,
            edges,
            disequalities,
        )
        val reverse = row.activator == LinearRow.ALWAYS || appendNegatedRealDifferenceEdges(
            extracted.vars,
            extracted.coeffs::get,
            row.relation,
            extracted.bound,
            row.strict,
            RealDifferenceFragment.ZERO,
            Lit.make(row.activator, false),
            edges,
            disequalities,
        )
        complete = complete && forward && reverse
    }
    return complete
}

private class ExtractedRealRow(
    val vars: IntArray,
    val coeffs: Array<BigFraction>,
    val bound: BigFraction,
)

@Suppress("ReturnCount")
private fun extractRealDifferenceRow(row: LinearRow): ExtractedRealRow? {
    val size = row.size
    if (size == 0) return null
    val vars = IntArray(size)
    for (k in 0 until size) {
        val ref = row.ref(k)
        if (!Term.isReal(ref)) return null
        vars[k] = Term.realVar(ref)
    }
    return when (val c = row.constants) {
        is IntegerConstants -> ExtractedRealRow(
            vars,
            Array(size) { BigFraction.ofLong(c.coeff(it)) },
            BigFraction.ofLong(c.bound),
        )

        is WideConstants -> ExtractedRealRow(
            vars,
            Array(size) { BigFraction.of(c.exactCoeff(it), BIG_ONE) },
            BigFraction.of(c.exactBound, BIG_ONE),
        )

        is RealConstants -> {
            val bound = BigFraction.ofDouble(c.bound) ?: return null
            val coeffs = Array(size) { k -> c.exactCoeff(k) ?: return null }
            ExtractedRealRow(vars, coeffs, bound)
        }
    }
}
