package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.certificationObserver
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.FloatLpRecession
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.LeafLinearEncoding
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction

internal class DirectLeafLinearEncoding(private val problem: Problem) : LeafLinearEncoding {
    override fun verify(point: Sample, cancellation: ExecutionControl): Boolean =
        !cancellation() && verifyRealCoordinates(problem, point, cancellation) is Verification.Accepted
}

internal fun LpRelaxation.leafResult(
    certified: CertifiedLpResult,
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    sink: LpStatsSink?,
    realPins: DoubleArray? = null,
): LeafRealResult {
    certified.float?.let { sink?.observeComponentSplit(it.blocks) }
    problem.emptyRealDomainLeaf()?.let { return it }
    if (problem.factors.any { it is Product && it.isReal && !it.hasCompleteLpCompletion() } &&
        certified.verdict != LpVerdict.INFEASIBLE) {
        return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    }
    if (certified.verdict == LpVerdict.INFEASIBLE) {
        return LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray(), refutingFactors = factorsOf(certified))
    }
    val point = leafPoint(certified, problem, objective, sample, realPins)
    return if (certified.floatUnboundedness == null && !point.hasPoint) {
        LeafRealResult(point.verdict, point.reals, point.exactReals,
            uncertifiedReals = certified.float?.let { floatReals(it.primal, problem, realPins) })
    } else point
}

internal fun LpRelaxation.factorsOf(certified: CertifiedLpResult): IntArray {
    val rows = certified.infeasibleRows
        ?: (certified.farkasRay ?: certified.floatInfeasibility)
            ?.let { ray -> ray.indices.filter { ray[it] != 0L }.toIntArray() }
        ?: return emptyIntArray()
    val factors = IntArrayList()
    val seen = IntHashSet()
    for (row in rows) {
        val factor = rowFactorIds.getOrElse(row) { -1 }
        if (factor >= 0 && seen.add(factor)) factors.add(factor)
    }
    return factors.toIntArray()
}

// An UNBOUNDED certificate keeps its ray only when provesUnbounded accepts it, else stands as FEASIBLE.
internal fun LpRelaxation.leafPoint(
    certified: CertifiedLpResult,
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    realPins: DoubleArray? = null,
): LeafRealResult {
    certified.floatOptimum?.let { float ->
        return LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, floatReals(float.primal, problem, realPins))
    }
    certified.floatUnboundedness?.let { return toleranceUnboundedLeaf(it, problem, objective, sample, realPins) }
    if (problem.factors.any { it is Product && it.isReal && it.finiteChoices?.hasGuards != true }) {
        return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    }
    val unboundedness = certified.unboundedness
    val primal = unboundedness?.witness?.primal ?: certified.exactPrimal
        ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    val exactReals = exactReals(primal, problem, realPins)
    val reals = DoubleArray(exactReals.size) { exactReals[it].toDouble() }
    if (unboundedness == null) return LeafRealResult(certified.verdict, reals, exactReals)
    val direction = realDirection(unboundedness.direction, problem)
    val point = sample.copy(reals = reals, exactReals = exactReals)
    return if (objective != null && direction != null && problem.provesUnbounded(objective, point, direction)) {
        LeafRealResult(LpVerdict.UNBOUNDED, reals, exactReals, direction)
    } else {
        LeafRealResult(LpVerdict.FEASIBLE, reals, exactReals)
    }
}

// A numerical unboundedness keeps its float ray only when the factors themselves recede along it from its iterate
// within the source tolerance; otherwise the iterate is a private proposal for an original-source check.
private fun LpRelaxation.toleranceUnboundedLeaf(
    recession: FloatLpRecession,
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    realPins: DoubleArray? = null,
): LeafRealResult {
    if (problem.factors.any { it is Product && it.isReal }) {
        return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    }
    val reals = floatReals(recession.point.primal, problem, realPins)
    val undecided = LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray(), uncertifiedReals = reals)
    val policy = problem.semantics.effective.feasibilityTolerance ?: return undecided
    val direction = recession.direction.map { BigFraction.ofDouble(it) ?: return undecided }
        .let { realDirection(it, problem) } ?: return undecided
    val point = sample.copy(reals = reals, exactReals = null)
    return if (objective != null && problem.provesUnboundedWithinTolerance(objective, point, direction, policy)) {
        LeafRealResult(LpVerdict.UNBOUNDED, reals, direction = direction)
    } else undecided
}

// Null when the direction moves a discrete column.
private fun LpRelaxation.realDirection(direction: List<BigFraction>, problem: Problem): List<BigFraction>? {
    val ray = MutableList(problem.numRealVars) { BigFraction.ZERO }
    for (col in direction.indices) {
        val r = colRealId.getOrElse(col) { -1 }
        when {
            r >= 0 -> ray[r] += BigFraction.ofLong(colRealSign[col].toLong()) * direction[col]
            col < colVarId.size && colVarId[col] >= 0 && !direction[col].isZero -> return null
        }
    }
    return ray
}

// Residual real-LP result at a full-assignment leaf: discrete rows already hold at the fixed values, so only
// real rows bind. FEASIBLE and ATTAINED_OPTIMUM are exact completions; TOLERANCE_OPTIMUM is a float optimum
// toleranceCheck accepted; UNBOUNDED adds a ray provesUnbounded checked, else the completion stays FEASIBLE, or a
// numerical ray the factors recede along within tolerance, with float reals only;
// INFEASIBLE is an exact conflict or a permitted numerical ray; INDETERMINATE degrades the leaf to unknown.
@InternalKlauseApi
class LeafRealResult(
    val verdict: LpVerdict,
    val reals: DoubleArray,
    val exactReals: List<BigFraction>? = null,
    val direction: List<BigFraction>? = null,
    // Factors whose rows an infeasibility proof combines.
    val refutingFactors: IntArray = emptyIntArray(),
    // A private numerical proposal; only an original-source point check may give it witness authority.
    val uncertifiedReals: DoubleArray? = null,
    // The value of the real part of the objective that the leaf approaches but does not attain, when its search
    // proved that; no point of the leaf reaches it.
    val unattainedInfimum: BigFraction? = null,
    // Whether the reals are a float point that tolerance semantics accept rather than an exact completion.
    val toleranceCompletion: Boolean =
        verdict == LpVerdict.TOLERANCE_OPTIMUM || (verdict == LpVerdict.UNBOUNDED && exactReals == null),
) {
    internal val hasPoint: Boolean get() = when (verdict) {
        LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM, LpVerdict.UNBOUNDED -> true
        else -> false
    }
}

internal fun Problem.emptyRealDomainLeaf(): LeafRealResult? = if (hasEmptyRealDomain()) {
    LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray())
} else null

internal fun LeafRealResult.checkedEncoding(
    encoded: LeafLinearEncoding,
    sample: Sample,
    cancellation: ExecutionControl,
): LeafRealResult {
    if (exactReals == null || verdict == LpVerdict.INFEASIBLE) return this
    val point = sample.copy(reals = reals, exactReals = exactReals)
    return if (encoded.verify(point, cancellation)) this
    else LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray(), uncertifiedReals = reals)
}

internal fun LeafRealResult.observeConsumption(sink: LpStatsSink?) {
    val claim = when (verdict) {
        LpVerdict.INFEASIBLE -> LpClaim.CONTRADICTION
        LpVerdict.FEASIBLE, LpVerdict.UNBOUNDED -> LpClaim.FEASIBLE_COMPLETION
        LpVerdict.ATTAINED_OPTIMUM -> LpClaim.ATTAINED_OPTIMUM
        else -> null
    }
    claim?.consumed(sink?.certificationObserver(LpRoute.STANDALONE))
}
