package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.certificationObserver
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.FloatLpRecession
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.solveAndCertify
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.LeafLinearEncoding
import com.eignex.klause.solver.validation.floatingOptimumAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.unscaledOptimumAcceptance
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

// Residual real-LP test at a full-assignment leaf: discrete rows already hold at the fixed values, so only
// real rows bind. FEASIBLE and ATTAINED_OPTIMUM are exact completions; TOLERANCE_OPTIMUM is a float optimum
// toleranceCheck accepted; UNBOUNDED adds a ray provesUnbounded checked, else the completion stays FEASIBLE, or a
// numerical ray the factors recede along within tolerance, with float reals only;
// INFEASIBLE is an exact conflict or a permitted numerical ray; INDETERMINATE degrades the leaf to unknown.
@InternalKlauseApi
fun leafRealFeasibility(
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    cancellation: ExecutionControl = ExecutionControl.Never,
    sink: LpStatsSink? = null,
    context: LpSolveContext = LpSolveContext.Production,
    pricing: LpPricingOptions = LpPricingOptions(),
    toleranceCheck: ((Sample) -> Boolean)? = null,
    sourceEncoding: LeafLinearEncoding? = null,
): LeafRealResult {
    problem.emptyRealDomainLeaf()?.let { return it }
    val encoded = sourceEncoding
        ?: DirectLeafLinearEncoding(problem).takeIf { problem.hasDirectLinearLeafSupport() }
        ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    val relaxation = CpToLpRelaxation(problem, objective, projections = null).build(SampleDomains(sample))
    // A single leaf LP on a continuous-heavy model can outlast the budget, so the solve honors cancellation;
    // a solve cut short returns INDETERMINATE, never an unsound verdict.
    return relaxation.solveLeaf(
        problem, objective, sample, encoded, cancellation, toleranceCheck, context, sink,
        solve = { floatAccept ->
            solveAndCertify(
                relaxation.model,
                cancellation = cancellation,
                observer = sink?.certificationObserver(LpRoute.STANDALONE),
                context = context,
                pricing = pricing,
                floatAccept = floatAccept,
                floatOffset = relaxation.objectiveConstant.toDouble(),
                claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
                acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
            )
        },
        polish = { retryRefusedFloatLeaf(relaxation, problem, sample, it, cancellation, context, pricing, sink) },
    ).also { it.observeConsumption(sink) }
}

// Reads one leaf solve under the source acceptance. [polish] re-solves for a point the given acceptance takes.
@Suppress("LongParameterList")
internal inline fun LpRelaxation.solveLeaf(
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    encoded: LeafLinearEncoding,
    cancellation: ExecutionControl,
    noinline toleranceCheck: ((Sample) -> Boolean)?,
    context: LpSolveContext,
    sink: LpStatsSink?,
    realPins: DoubleArray? = null,
    solve: (((FloatLpResult) -> Boolean)?) -> CertifiedLpResult,
    polish: (FloatLeafRetry) -> LeafRealResult?,
): LeafRealResult {
    val accept = toleranceCheck.floatingOptimumAcceptance()
    val unscaled = toleranceCheck.unscaledOptimumAcceptance()
    var refused = false
    val certified = solve(
        accept?.let { check ->
            { result ->
                check(sample.copy(reals = floatReals(result.primal, problem, realPins))).also {
                    if (!it) refused = true
                }
            }
        },
    )
    val target = retryTargetForFloatLeaf(
        certified, this, problem, sample, accept, unscaled, refused, context.numericalDeductions, realPins,
    )
    val polished = if (target != null && !cancellation()) polish(target) else null
    return (polished ?: leafResult(certified, problem, objective, sample, sink, realPins))
        .checkedEncoding(encoded, sample, cancellation)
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
    certified.floatOptimum?.let { float ->
        return LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, floatReals(float.primal, problem, realPins))
    }
    certified.floatUnboundedness?.let { return toleranceUnboundedLeaf(it, problem, objective, sample, realPins) }
    if (certified.verdict == LpVerdict.INFEASIBLE) {
        return LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray(), refutingFactors = factorsOf(certified))
    }
    val exact = exactLeafResult(certified, problem, objective, sample, realPins)
    return if (exact.verdict in setOf(LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND)) {
        LeafRealResult(exact.verdict, exact.reals, exact.exactReals,
            uncertifiedReals = certified.float?.let { floatReals(it.primal, problem, realPins) })
    } else exact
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
internal fun LpRelaxation.exactLeafResult(
    certified: CertifiedLpResult,
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    realPins: DoubleArray? = null,
): LeafRealResult {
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
internal fun LpRelaxation.toleranceUnboundedLeaf(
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
)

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
