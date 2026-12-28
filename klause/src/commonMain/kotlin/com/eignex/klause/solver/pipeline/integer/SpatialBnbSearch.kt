package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.NumericalSpatialBnbSearch
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialBnbGraphBuilder
import com.eignex.klause.bnb.SpatialBnbGraphResult
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.bnb.linear.NumericalSourceRays
import com.eignex.klause.bnb.toOutwardUpperDouble
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.lp.LpTuning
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
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.FactorOwner
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.IntVariableOwner
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.source.PreparedFactorQuadratic
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.readsRealSlack
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.qfnia.checkNonlinearSource
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun executeNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): PolynomialTheoryExecution {
    val search = searchNumericalNonlinearInteger(
        projection, params, goal = null, bnbTuning = bnbTuning, lpTuning = lpTuning,
    )
    val witness = search.incumbent
    val result = when {
        witness != null -> OpenTheoryResult.Sat(OpenTheoryAssignment.Sampled(witness), search.stats)
        search.complete -> OpenTheoryResult.Unsat(search.stats)
        else -> OpenTheoryResult.Unknown(search.reason, search.stats)
    }
    return PolynomialTheoryExecution(
        result,
        PolynomialTheoryStats(workSpent = search.scope.work),
        search.scope.resource,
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
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): OpenTheoryExecution {
    val semantics = projection.original.semantics
    val publication = SourcePublicationObserver(onAccepted)
    val goal = NumericalIntegerGoal(
        objective, maximize, semantics.effective.optimalityTolerance, publication, factorQuadratic,
    )
    return publication.execute {
        val search = searchNumericalNonlinearInteger(
            projection, params, goal, factorQuadratic, bnbTuning, lpTuning,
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
    val absoluteGap = optimalityTolerance?.absolute?.let { BigFraction.of(it.numerator, it.denominator).toDouble() }
        ?: 0.0
    val relativeGap = optimalityTolerance?.relative?.let { BigFraction.of(it.numerator, it.denominator).toDouble() }
        ?: 0.0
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
    val scope: QuadraticNativeScope,
    // Whether a checked ray improves the objective forever from an accepted source point.
    val unbounded: Boolean = false,
)

@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
private fun searchNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
    goal: NumericalIntegerGoal?,
    factorQuadratic: PreparedFactorQuadratic? = null,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): NumericalIntegerSearch {
    val polynomial = params.polynomial
    val backtrack = polynomial.strategy.backtrack.withAssumptions(polynomial.strategy.assumptions)
    val budget = params.nodeBudget ?: backtrack.nodeBudget ?: polynomial.strategy.localSearch.nodeBudget
    val maxNodes = minOf(
        params.maximumCandidates,
        backtrack.maxDecisions,
        backtrack.maxInstructions ?: Long.MAX_VALUE,
    )
    val scope = QuadraticNativeScope(polynomial, concurrent = false)
    val stop = scope.numerical or backtrack.cancellation
    fun unsearched(reason: TerminationReason) = NumericalIntegerSearch(
        null, false, Double.NEGATIVE_INFINITY, reason, SolveStats.EMPTY, scope,
    )
    if (stop() || maxNodes <= 0L || budget?.exhausted() == true) {
        return unsearched(if (stop()) scope.reason() else TerminationReason.BudgetExhausted)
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
        return unsearched(if (stop()) scope.reason() else TerminationReason.BudgetExhausted)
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
            val absTol = BigFraction.of(tol.absolute.numerator, tol.absolute.denominator).toDouble()
            val relTol = BigFraction.of(tol.relative.numerator, tol.relative.denominator).toDouble()
            val realScope = RealToleranceScope.of(source)
            val cpAssumptions = backtrack.assumptions.forFiniteNonlinearPeer(cp)
            val cpCheck = if (cp.problem.numFactors > 0) FinitePointCheck(cp.problem) else null
            val identityCp = projection.finiteOwnership != null && cp.problem.numIntVars == source.numIntVars &&
                (0 until source.numIntVars).all { cp.sourceId(it) == it }
            val bakedFinite = if (identityCp) cp.problem.bake(stop) else null
            val discreteFormula = (projection.discreteWitnessFormula ?: projection.formula.formula)
                .takeUnless { it is PolynomialRealFormula.Constant && it.value }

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
                if (discreteFormula != null) {
                    val arith = PolynomialArithmetic(
                        scope.polynomial or checkStop,
                        PolynomialLimits(polynomial.maximumDenseCoefficients, polynomial.maximumMatrixCells),
                    )
                    val alg = AlgebraicArithmetic(arith)
                    val intCount = projection.formula.integerCoordinates.size
                    val vals = List(projection.formula.numericCount) { col ->
                        if (col < intCount) alg.rational(BigFraction.ofLong(sample.intValue(col)))
                        else alg.rational(
                            BigFraction.ofDouble(sample.approximateRealValue(col - intCount))
                                ?: return SpatialWitnessOutcome.Rejected,
                        )
                    }
                    val bools = BooleanArray(source.numBoolVars) { sample.boolValue(it) }
                    val holds = checkNonlinearSource(discreteFormula, QfNraAssignment(bools, vals), arith)
                    if (checkStop()) return SpatialWitnessOutcome.Rejected
                    if (!holds) return SpatialWitnessOutcome.Refuted
                }
                val projected = factorQuadratic?.projectSample(sample) ?: sample
                return realScope.verify(source, projected, tol, checkStop, integerRows = true).failure()
            }
            fun checkSource(sample: Sample, checkStop: ExecutionControl): SpatialWitnessOutcome {
                refusal(sample, checkStop)?.let { return it }
                val projected = factorQuadratic?.projectSample(sample) ?: sample
                val outcome = goal?.accept(sample, checkStop) ?: SpatialWitnessOutcome.Accepted(0.0, null, projected)
                if (outcome is SpatialWitnessOutcome.Accepted) incumbent = outcome.witness as Sample
                return outcome
            }
            fun guarded(check: () -> SpatialWitnessOutcome): SpatialWitnessOutcome = try {
                check()
            } catch (_: PolynomialInterrupted) {
                SpatialWitnessOutcome.Rejected
            } catch (failure: PolynomialResourceLimit) {
                scope.decline(failure.resource)
                SpatialWitnessOutcome.Rejected
            }
            val config = SpatialBnbConfig(
                numericalMode = true,
                feasibilityTolerance = absTol,
                operatorResidualAbsTol = absTol,
                operatorResidualRelTol = relTol,
                absoluteGap = goal?.absoluteGap ?: 0.0,
                relativeGap = goal?.relativeGap ?: 0.0,
                optimalityTolerance = goal?.optimalityTolerance,
                satisfactionOnly = goal == null,
                discreteSource = source.numRealVars == 0,
                tuning = bnbTuning,
                lpEngineTuning = lpTuning.engine,
            )
            val checker = SpatialWitnessChecker { point, _, checkStop ->
                val sample = build.toSample(point, config.integralityTolerance)
                if (sample == null) SpatialWitnessOutcome.Rejected else guarded { checkSource(sample, checkStop) }
            }
            val rays = goal?.let {
                NumericalSourceRays(
                    working,
                    if (it.maximize) it.objective.negated() else it.objective,
                    tol,
                    lpTuning,
                ) { id ->
                    backtrack.assumptions.intValueOrNull(id) != null
                }
            }?.takeIf { it.mayDescend }
            // The relaxation's own ray need not follow a product, so one is sought from the node's rounded point.
            val rayChecker = rays?.let { directions ->
                { primal: DoubleArray, _: DoubleArray, checkStop: ExecutionControl ->
                    val raw = build.roundedPoint(primal, checkStop)
                        ?.let { build.toSample(it, config.integralityTolerance) }
                    val anchor = if (raw != null && factorQuadratic != null) {
                        factorQuadratic.completeLoweredSample(factorQuadratic.projectSample(raw), checkStop)
                    } else raw
                    if (anchor == null || !directions.admits(anchor)) null else {
                        val outcome = guarded {
                            refusal(anchor, checkStop) ?: if (directions.descendFrom(anchor, checkStop)) {
                                checkSource(anchor, checkStop)
                                val projected = factorQuadratic?.projectSample(anchor) ?: anchor
                                SpatialWitnessOutcome.Accepted(0.0, null, projected)
                            } else SpatialWitnessOutcome.Rejected
                        }
                        (outcome as? SpatialWitnessOutcome.Accepted)?.witness
                    }
                }
            }
            NumericalSpatialBnbSearch(
                build = build,
                bakedFinite = bakedFinite,
                backtrack = backtrack.copy(nodeBudget = budget, cancellation = stop),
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
    val closed = when (terminal) {
        is BnbTerminal.Optimal, BnbTerminal.Infeasible, is BnbTerminal.ExhaustedByCutoff -> true
        else -> false
    }
    val dualBound = when (terminal) {
        is BnbTerminal.Optimal -> if (terminal.gapClosed && terminal.dualBound.isFinite()) {
            terminal.dualBound
        } else if (terminal.dualBound.isFinite() && terminal.dualBound < terminal.objective) {
            terminal.dualBound
        } else {
            terminal.objective
        }
        is BnbTerminal.ExhaustedByCutoff -> terminal.dualBound
        else -> Double.NEGATIVE_INFINITY
    }
    val reason = when {
        polynomial.timeout() || stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
        polynomial.cancellation() || backtrack.cancellation() -> TerminationReason.Cancelled
        scope.resource != null -> TerminationReason.RepresentationDeclined
        scope.stopped -> scope.reason()
        stop() -> TerminationReason.Cancelled
        budget?.exhausted() == true -> TerminationReason.BudgetExhausted
        terminal is BnbTerminal.Stopped -> terminal.reason
        else -> TerminationReason.RepresentationDeclined
    }
    return NumericalIntegerSearch(
        incumbent, closed && (goal != null || refutesNumerically) && !stop(), dualBound, reason, sink.snapshot(), scope,
        unbounded = terminal is BnbTerminal.Unbounded && !stop(),
    )
}
