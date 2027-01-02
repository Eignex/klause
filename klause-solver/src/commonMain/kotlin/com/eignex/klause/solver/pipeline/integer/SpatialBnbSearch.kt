package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.NumericalSpatialBnbSearch
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialBnbGraphBuilder
import com.eignex.klause.bnb.SpatialBnbGraphResult
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.bnb.closedBound
import com.eignex.klause.bnb.linear.NumericalSourceRays
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.numericalBudget
import com.eignex.klause.solver.open.stopReason
import com.eignex.klause.solver.pipeline.polynomial.spatialCpTrailOpener
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.FactorOwner
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.IntVariableOwner
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.PreparedFactorQuadratic
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.checkPointRestrictions
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.solver.validation.finite.checkOpenIntegerBounds
import com.eignex.klause.solver.validation.finite.verifyOpenDiscreteFactors
import com.eignex.klause.solver.validation.publishableSample
import com.eignex.klause.solver.validation.readsRealSlack
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.toOutwardUpperDouble
import com.eignex.util.numbers.BigFraction

internal fun executeNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): PolynomialTheoryExecution {
    val search = searchNumericalNonlinearInteger(
        projection, params, goal = null, tuning = tuning,
    )
    val witness = search.incumbent
    val result = when {
        witness != null -> OpenTheoryResult.Sat(OpenTheoryAssignment.Sampled(witness), search.stats)
        search.complete -> OpenTheoryResult.Unsat(search.stats)
        else -> OpenTheoryResult.Unknown(search.reason, search.stats)
    }
    return PolynomialTheoryExecution(
        result,
        PolynomialTheoryStats(workSpent = search.work),
        nativeWorkScope = "numerical-nonlinear-integer",
    )
}

/** Minimize or maximize [objective] over the same boxes; an optimum carries the bound that closed its gap. */
internal fun optimizeNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
    objective: LinearObjective,
    maximize: Boolean,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    factorQuadratic: PreparedFactorQuadratic? = null,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): OpenTheoryExecution {
    val semantics = projection.original.semantics
    val publication = SourcePublicationObserver(onAccepted)
    val goal = NumericalIntegerGoal(
        objective, maximize, semantics.effective.optimalityTolerance, publication, factorQuadratic,
    )
    return publication.execute {
        val search = searchNumericalNonlinearInteger(
            projection, params, goal, factorQuadratic, tuning,
        )
        val point = search.incumbent?.let { OpenTheoryAssignment.Sampled(it.withSourceSemantics(semantics)) }
        val value = goal.exactValue
        val result = when {
            search.unbounded && point != null && value != null ->
                OpenTheoryOptimum.Unbounded(point, value, search.stats, semantics = semantics)
            search.complete && point == null -> OpenTheoryOptimum.Infeasible(search.stats, semantics = semantics)
            search.complete && point != null && value != null -> OpenTheoryOptimum.Optimal(
                point, value, search.stats, semantics = semantics,
                gapBound = search.dualBound.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) }
                    ?.takeIf { it < value },
            )
            else -> OpenTheoryOptimum.Bounded(point, value, search.reason, search.stats, semantics = semantics)
        }
        OpenTheoryExecution.Optimize(result, OpenEvidence(publication = publication.latest))
    }
}

/** Objective of one box search in minimization sense, with the best checked source point it has accepted. */
private class NumericalIntegerGoal(
    val objective: LinearObjective,
    val maximize: Boolean,
    val optimalityTolerance: OptimalityTolerance?,
    private val publication: SourcePublicationObserver,
    private val factorQuadratic: PreparedFactorQuadratic? = null,
) {
    var exactValue: BigFraction? = null
        private set
    var value = Double.POSITIVE_INFINITY
        private set

    fun accept(sample: Sample, stop: ExecutionControl): SpatialWitnessOutcome {
        val projected = factorQuadratic?.projectSample(sample) ?: sample
        val original = if (factorQuadratic != null) {
            factorQuadratic.evaluateExact(projected, stop) ?: return SpatialWitnessOutcome.Rejected
        } else {
            objective.evaluateExact(sample)
        }
        val minimized = if (maximize) original.negated() else original
        val upper = minimized.toOutwardUpperDouble()
        val standing = exactValue
        if (!upper.isFinite()) return SpatialWitnessOutcome.Rejected
        if (standing != null && minimized >= standing) return SpatialWitnessOutcome.Refuted
        exactValue = minimized
        value = upper
        publication.accepted(projected, SourceValue.Rational(original))
        return SpatialWitnessOutcome.Accepted(upper, minimized, projected)
    }
}

private fun Verification<*, *>.failure(): SpatialWitnessOutcome? = when (this) {
    is Verification.Accepted -> null
    is Verification.Rejected -> SpatialWitnessOutcome.Refuted
    is Verification.Indeterminate -> SpatialWitnessOutcome.Rejected
}

private class NumericalIntegerSearch(
    val incumbent: Sample?,
    // Whether every box was closed under relaxations that cover the accepted source points.
    val complete: Boolean,
    val dualBound: Double,
    val reason: TerminationReason,
    val stats: SolveStats,
    val work: Long,
    // Whether a checked ray improves the objective forever from an accepted source point.
    val unbounded: Boolean = false,
)

@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
private fun searchNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
    goal: NumericalIntegerGoal?,
    factorQuadratic: PreparedFactorQuadratic? = null,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): NumericalIntegerSearch {
    val polynomial = params.polynomial
    val backtrack = polynomial.strategy.backtrack.withAssumptions(polynomial.strategy.assumptions)
    val budget = params.nodeBudget ?: polynomial.strategy.nodeBudget
    val maxNodes = minOf(params.maximumCandidates, backtrack.decisionLimit)
    val workBudget = polynomial.numericalBudget(concurrent = false)
    val stop = workBudget or backtrack.cancellation
    fun stopReason() = polynomial.stopReason {
        if (backtrack.cancellation()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted
    }
    fun unsearched(reason: TerminationReason) = NumericalIntegerSearch(
        null, false, Double.NEGATIVE_INFINITY, reason, SolveStats.EMPTY, workBudget.spent,
    )
    if (stop() || maxNodes <= 0L || budget?.exhausted() == true) {
        return unsearched(if (stop()) stopReason() else TerminationReason.BudgetExhausted)
    }
    val source = projection.original
    val working = projection.model
    val owner = projection.finiteOwnership ?: ComponentPlan(
        working, Array(working.numIntVars) { IntVariableOwner.THEORY },
        Array(working.numFactors) { FactorOwner.THEORY }, ProblemPipeline.UNSUPPORTED_OPEN,
        factorProjections = projection.projections,
    )
    val cp = owner.cpProjection(working, emptyMap(), stop)
    if (cp == null || stop() || budget?.exhausted() == true) {
        return unsearched(if (stop()) stopReason() else TerminationReason.BudgetExhausted)
    }
    val hasOpenRestrictions = with(backtrack.assumptions.deductions) {
        intMinKeys.any { cp.cpId(it) < 0 } || intMaxKeys.any { cp.cpId(it) < 0 } ||
            intHoleVarIds.any { cp.cpId(it) < 0 } || intSetKeys.any { cp.cpId(it) < 0 }
    }
    if (hasOpenRestrictions) return unsearched(TerminationReason.Unsupported)
    val refutesNumerically = projection.refutesSource && !source.readsRealSlack()
    val sink = SolveStatsSink("numerical-nonlinear-integer", LpRoute.STANDALONE).apply { start() }
    val built = SpatialBnbGraphBuilder.build(
        problem = working,
        objective = goal?.objective,
        maximize = goal?.maximize == true,
        assumptions = backtrack.assumptions,
        view = null,
        quadratic = null,
        functionReals = null,
        stop = stop,
        toleranceSource = source,
    )
    var incumbent: Sample? = null
    val terminal = when (built) {
        SpatialBnbGraphResult.Infeasible -> BnbTerminal.Infeasible
        SpatialBnbGraphResult.Unsupported -> null
        is SpatialBnbGraphResult.Ready -> {
            val build = built.build
            val tol = requireNotNull(source.semantics.effective.feasibilityTolerance)
            val absTol = tol.absolute.toDouble()
            val relTol = tol.relative.toDouble()
            val realScope = RealToleranceScope.of(source)
            val cpAssumptions = backtrack.assumptions.forFiniteNonlinearPeer(cp)
            val cpCheck = if (cp.problem.numFactors > 0) FinitePointCheck(cp.problem) else null
            val identityCp = projection.finiteOwnership != null && cp.problem.numIntVars == source.numIntVars &&
                (0 until source.numIntVars).all { cp.sourceId(it) == it }
            val bakedFinite = if (identityCp) cp.problem.bake(stop) else null
            val relaxesDiscreteRows = source.semantics.relaxesRows(0)
            val discreteIndices = source.factors.indices.filter { id ->
                owner.factorOwner(id) != FactorOwner.CP &&
                    source.factors[id].variables.reals.isEmpty() &&
                    !(relaxesDiscreteRows && source.factors[id] is Linear)
            }
            val discreteProjection = if (discreteIndices.isNotEmpty()) {
                PropagationProblem(source, projection.projections.forEngineView(source))
            } else null

            // Why the source refuses the point, or null when it is feasible.
            fun refusal(sample: Sample, checkStop: ExecutionControl): SpatialWitnessOutcome? {
                if (cpCheck != null) {
                    val cpInts = LongArray(cp.problem.numIntVars) { sample.intValue(cp.sourceId(it)) }
                    val cpSample = Sample(
                        BooleanArray(cp.problem.numBoolVars) { sample.boolValue(it) },
                        cpInts,
                        DoubleArray(0),
                    )
                    cpCheck.check(Candidate(cpSample, Unit), checkStop, cpAssumptions).failure()?.let { return it }
                }
                checkPointRestrictions(sample, backtrack.assumptions, checkStop)?.failure()?.let { return it }
                checkOpenIntegerBounds(source, sample, checkStop)?.failure()?.let { return it }
                if (discreteProjection != null) {
                    verifyOpenDiscreteFactors(source, sample, checkStop, discreteProjection, discreteIndices)
                        .failure()?.let { return it }
                }
                val projected = factorQuadratic?.projectSample(sample) ?: sample
                return realScope.verify(source, projected, tol, checkStop, integerRows = relaxesDiscreteRows).failure()
            }
            fun checkSource(sample: Sample, checkStop: ExecutionControl): SpatialWitnessOutcome {
                refusal(sample, checkStop)?.let { return it }
                val projected = factorQuadratic?.projectSample(sample) ?: sample
                val published = realScope.publishableSample(source, projected, tol, checkStop)
                    ?: return SpatialWitnessOutcome.Rejected
                val candidate = if (published === projected) sample
                else if (factorQuadratic == null) published
                else factorQuadratic.completeLoweredSample(published, checkStop)
                    ?: return SpatialWitnessOutcome.Rejected
                val outcome = goal?.accept(candidate, checkStop) ?: SpatialWitnessOutcome.Accepted(0.0, null, published)
                if (outcome is SpatialWitnessOutcome.Accepted) incumbent = outcome.witness as Sample
                return outcome
            }
            val config = SpatialBnbConfig(
                feasibilityTolerance = absTol,
                operatorResidualAbsTol = absTol,
                operatorResidualRelTol = relTol,
                optimalityTolerance = goal?.optimalityTolerance,
                satisfactionOnly = goal == null,
                discreteSource = source.numRealVars == 0,
                tuning = tuning.bnb,
                lpEngineTuning = tuning.lp.engine,
            )
            val checker = SpatialWitnessChecker { point, _, checkStop ->
                val sample = build.toSample(point, config.integralityTolerance)
                if (sample == null) SpatialWitnessOutcome.Rejected else checkSource(sample, checkStop)
            }
            val rays = goal?.let {
                NumericalSourceRays.forObjective(working, it.objective, it.maximize, tol, tuning.lp) { id ->
                    backtrack.assumptions.intValueOrNull(id) != null
                }
            }
            // The relaxation's own ray need not follow a product, so one is sought from the node's rounded point.
            val rayChecker = rays?.let { directions ->
                { primal: DoubleArray, _: DoubleArray, checkStop: ExecutionControl ->
                    val raw = build.roundedPoint(primal, checkStop)
                        ?.let { build.toSample(it, config.integralityTolerance) }
                    val anchor = if (raw != null && factorQuadratic != null) {
                        factorQuadratic.completeLoweredSample(factorQuadratic.projectSample(raw), checkStop)
                    } else raw
                    if (anchor == null || !directions.admits(anchor)) null else {
                        val outcome = refusal(anchor, checkStop) ?: if (directions.descendFrom(anchor, checkStop)) {
                            checkSource(anchor, checkStop)
                            val projected = factorQuadratic?.projectSample(anchor) ?: anchor
                            SpatialWitnessOutcome.Accepted(0.0, null, projected)
                        } else SpatialWitnessOutcome.Rejected
                        (outcome as? SpatialWitnessOutcome.Accepted)?.witness
                    }
                }
            }
            NumericalSpatialBnbSearch(
                build = build,
                openDiscreteTrail = spatialCpTrailOpener(bakedFinite, backtrack.assumptions, build.graph),
                nodeBudget = budget,
                sink = sink,
                config = config,
                witnessChecker = checker,
                checkUnboundedRay = rayChecker,
                extraPrimalProposals = null,
                lifetimeStop = stop,
            ).use { it.runToEnd(maxNodes) }
        }
    }
    sink.stop()
    val closedBound = terminal?.closedBound
    val reason = when {
        polynomial.timeout() || stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
        polynomial.cancellation() || backtrack.cancellation() -> TerminationReason.Cancelled
        workBudget.limitReached -> TerminationReason.BudgetExhausted
        stop() -> TerminationReason.Cancelled
        budget?.exhausted() == true -> TerminationReason.BudgetExhausted
        terminal is BnbTerminal.Stopped -> terminal.reason
        else -> TerminationReason.RepresentationDeclined
    }
    return NumericalIntegerSearch(
        incumbent, closedBound != null && (goal != null || refutesNumerically) && !stop(),
        closedBound ?: Double.NEGATIVE_INFINITY, reason, sink.snapshot(), workBudget.spent,
        unbounded = terminal is BnbTerminal.Unbounded && !stop(),
    )
}
