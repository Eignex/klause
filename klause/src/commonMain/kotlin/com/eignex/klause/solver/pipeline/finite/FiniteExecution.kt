package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.provesUnbounded
import com.eignex.klause.lp.relaxation.provesUnboundedWithinTolerance
import com.eignex.klause.portfolio.FiniteObjectiveBound
import com.eignex.klause.presolve.ObjectiveAdjustment
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.linear.hasNominalFloatOperands
import com.eignex.klause.projection.encodingPreparationScope
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.exactly
import com.eignex.klause.solver.execution.FinitePipelinePreparation
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveImprovement
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.FiniteSolveResult
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.neighborhood.JointRepairObservation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.remapped
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.requestsNumericalJointRepair
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.withPresolve
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration
import kotlin.time.TimeSource

/** Prepare the canonical finite model and optional heuristic view, then execute the selected engine route. */
internal fun FinitePipeline.solve(request: FiniteSolveRequest, callbacks: FiniteSolveCallbacks): FiniteSolveResult =
    solve(request, callbacks, request.lpSolveContext)

internal fun FinitePipeline.solve(request: FiniteSolveRequest, callbacks: FiniteSolveCallbacks,
    numericalCompanions: TheoryParams): FiniteSolveResult =
    solve(request, callbacks, request.lpSolveContext, numericalCompanions)

internal fun FinitePipeline.solve(
    request: FiniteSolveRequest,
    callbacks: FiniteSolveCallbacks,
    lpSolveContext: LpSolveContext,
    numericalCompanions: TheoryParams? = null,
    onPortfolioLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
    onPortfolioGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
    onPortfolioJointRepair: ((String, Long, JointRepairObservation) -> Unit)? = null,
    onPortfolioSession: ((String, PropagationSession) -> Unit)? = null,
    onPortfolioRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
): FiniteSolveResult {
    require(request.engine == FiniteEngine.FIXED || lpSolveContext == request.lpSolveContext) {
        "custom LP dependencies require the fixed finite route"
    }
    val containingStop = request.shape.sourceInvocation?.let {
        val owner = if (request.cancellation.accounting != null) request.cancellation else it.cancellation
        request.cancellation.withAccounting(owner).includingStop(it.cancellation).encodingPreparationScope()
    } ?: request.cancellation
    val validation = request.shape.sourceInvocation?.source?.takeIf { it.witnessValidators.isNotEmpty() }?.let {
        SourceWitnessPublication(it, containingStop)
    }
    val publicationCallbacks = validation?.callbacks(callbacks) ?: callbacks
    val stop = validation?.let { containingStop or it.stop } ?: containingStop
    val nominalOperands = request.engine.isWitnessOnly && request.shape.finiteProblem.hasNominalFloatOperands()
    fun result(
        preparation: FinitePipelinePreparation,
        elapsed: Duration,
        outcome: FiniteSolveOutcome,
        nativeSourceResult: SolveResult? = null,
        nativeSourceMinimum: MinimizeResult? = null,
        completeSearchAdmitted: Boolean? = null,
        nativeObjectiveBound: FiniteObjectiveBound? = null,
    ): FiniteSolveResult =
        FiniteSolveResult(preparation, elapsed, outcome, nativeSourceResult, nativeSourceMinimum)
            .also {
                it.bindCompleteSearchAdmission(completeSearchAdmitted)
                it.nativeObjectiveBound = nativeObjectiveBound
            }
            .let { if (nominalOperands) it.withoutExhaustiveClaims() else it }
            .let { validation?.qualify(it) ?: it }
    if (request.shape.sourceInvocation != null && stop()) {
        return result(
            FinitePipelinePreparation(request.shape.problem, request.shape.linearObjective, { it }, null),
            Duration.ZERO,
            FiniteSolveOutcome.Completed(FiniteSolveVerdict.UNKNOWN, SolveStats.EMPTY, 0L, null, 0L)
                .withTerminationReason(request.interruptedReason()),
        )
    }
    val sourcePlan = request.shape.preparedPlan
    if (request.shape.sourceInvocation != null && !request.prepareOnly &&
        sourcePlan.decline != PreparedPlanDecline.RESOURCE &&
        !sourcePlan.capabilities.admission(request.engine, request.operation).runnable
    ) {
        return result(
            FinitePipelinePreparation(request.shape.problem, request.shape.linearObjective, { it }, null),
            Duration.ZERO,
            FiniteSolveOutcome.Completed(FiniteSolveVerdict.UNKNOWN, SolveStats.EMPTY, 0L, null, 0L)
                .withTerminationReason(TerminationReason.Unsupported),
        )
    }
    val preparationStart = TimeSource.Monotonic.markNow()
    var preparation = prepare(request.preparationRequest(stop))
    var preparationElapsed = preparationStart.elapsedNow()
    if (request.prepareOnly) return result(preparation, preparationElapsed, FiniteSolveOutcome.PreparedOnly)
    if (preparation.presolve?.infeasible == true) {
        return result(
            preparation,
            preparationElapsed,
            FiniteExecutionResult.Completed(
                FiniteExecutionVerdict.UNSAT,
                SolveStats.EMPTY,
                0,
                null,
                0,
            ).toSolveOutcome().withPresolve(preparation.presolve),
        )
    }
    val executionPlan = preparation.executionPlan ?: request.shape.preparedPlan
    val searchHints = if (request.shape.sourceInvocation == null) {
        request.shape.searchHints
    } else {
        request.shape.searchHints?.let { hints ->
            preparation.sourceMapping?.let { hints.remapped(it, stop) }
        }
    }
    if ((request.shape.sourceInvocation != null && stop()) || executionPlan.decline == PreparedPlanDecline.RESOURCE) {
        return result(
            preparation,
            preparationElapsed,
            FiniteSolveOutcome.Completed(FiniteSolveVerdict.UNKNOWN, SolveStats.EMPTY, 0L, null, 0L)
                .withTerminationReason(request.interruptedReason()),
        )
    }
    if ((request.shape.sourceInvocation != null || preparation.problem !is BakedProblem) &&
        !executionPlan.capabilities.admission(request.engine, request.operation).runnable
    ) {
        return result(
            preparation,
            preparationElapsed,
            FiniteSolveOutcome.Completed(FiniteSolveVerdict.UNKNOWN, SolveStats.EMPTY, 0L, null, 0L)
                .withTerminationReason(TerminationReason.Unsupported),
        )
    }
    val invocation = request.shape.sourceInvocation
    val linearSource = invocation?.linearSource
    val permitsToleranceOptimum = invocation == null || invocation.arithmetic == SourceArithmetic.NUMERICAL
    val checkLinearSource: ((Sample, ExecutionControl) -> Boolean)? = linearSource?.let {
        { sample, checking ->
            it.check(sample, checking) is LinearSourceCheck.Accepted &&
                request.toleranceCheck?.invoke(sample) != false
        }
    }
    val numericalRepairCheck = invocation?.takeIf { it.requestsNumericalJointRepair }
        ?.let {
            val check = requireNotNull(checkLinearSource)
            val rebuildSteps = preparation.sourceMapping?.stages.orEmpty().sumOf { it.rebuild.steps.size.toLong() }
            val verify: (Sample, ExecutionControl) -> Boolean = { sample, checking ->
                checking.charge(rebuildSteps)
                !checking() && check(preparation.reconstruct(sample), checking)
            }
            verify
        }
    val sourceCheck: ((Sample) -> Boolean)? = if (linearSource == null) {
        // A model handed over without an invocation brings its tolerance only to LPs that decide within it; a caller's
        // exact LP context keeps deciding its leaves exactly.
        val accepted = invocation?.source?.problem
            ?: request.shape.problem.takeIf { lpSolveContext.numericalDeductions }
        val check = request.toleranceCheck ?: accepted?.let { capturedRealAcceptance(it, stop) }
        check?.let {
            val acceptance = it as? FiniteSourceAcceptance
            FiniteSourceAcceptance(
                it,
                permitsToleranceOptimum && it.permitsToleranceOptimum(),
                acceptance?.objective,
                unscaledAccept = acceptance?.unscaledAccept,
            )
        }
    } else {
        val linearPermits = permitsToleranceOptimum &&
            (request.toleranceCheck == null || request.toleranceCheck.permitsToleranceOptimum())
        val unscaledLinear = if (linearPermits && linearSource.view.source.semantics.relaxesFeasibility &&
            !linearSource.acceptedModelExact &&
            linearSource.view.source.semantics.effective.feasibilityTolerance?.relative == SemanticRational.ZERO
        ) {
            { sample: Sample ->
                val checked = linearSource.check(sample, stop) as? LinearSourceCheck.Accepted
                checked != null && checked.witness.scaledRowExponents.isEmpty() &&
                    request.toleranceCheck?.invoke(sample) != false
            }
        } else null
        FiniteSourceAcceptance(
            { sample -> requireNotNull(checkLinearSource)(sample, stop) },
            permitsToleranceOptimum = linearPermits,
            objective = if (linearSource.view.source.objective == null) null else { sample ->
                val checked = linearSource.check(sample, stop) as? LinearSourceCheck.Accepted
                checked?.witness?.objective?.let { value ->
                    val scaled = value * linearSource.view.objectiveScale
                    if (linearSource.view.source.objective.sense == ObjectiveSense.MAXIMIZE)
                        scaled.negated() else scaled
                }
            },
            unscaledAccept = unscaledLinear,
        )
    }
    val scorer = request.shape.callerObjective?.let { score ->
        val mapping = preparation.sourceMapping
        check(mapping == null || mapping.guarantees.coversSource) { "presolve lost source points a score may prefer" }
        sourceScorer(score, mapping, invocation?.request?.scoreFrame)
    }
    val execution = executeIndependent(
        // A custom LP policy can depend on the order of whole-model incumbent callbacks.
        preparation.layout.takeIf { request.toleranceCheck == null && lpSolveContext == request.lpSolveContext },
        FiniteExecutionRequest(
            problem = preparation.executableProblem(),
            preparedPlan = executionPlan,
            engine = request.engine,
            optimize = request.shape.optimize,
            objective = preparation.objective,
            scorer = scorer,
            searchHints = searchHints,
            cores = request.cores,
            executionOptions = request.executionOptions,
            randomSeed = request.randomSeed,
            defaultArms = request.defaultArms,
            lpConfig = request.lpConfig,
            cancellation = stop,
            nodeBudget = request.nodeBudget,
            solveBudgetMillis = request.solveBudgetMillis,
            allSolutions = request.allSolutions ||
                (request.shape.sourceInvocation != null && request.operation == ExecutionOperation.ENUMERATE),
            solutionCap = request.solutionCap,
            deadlineExceeded = request.deadlineExceeded,
            onEvent = request.onEvent,
            onPortfolioEvent = request.onPortfolioEvent,
            onPortfolioFault = request.onPortfolioFault,
            lpSolveContext = lpSolveContext,
            onPortfolioLpQuery = onPortfolioLpQuery,
            onPortfolioGuidance = onPortfolioGuidance,
            onPortfolioJointRepair = onPortfolioJointRepair,
            onPortfolioSession = onPortfolioSession,
            onPortfolioRootPoint = onPortfolioRootPoint,
            toleranceCheck = sourceCheck?.let { check ->
                val numerical = lpSolveContext.numericalDeductions && check.permitsToleranceOptimum()
                val acceptance = check as? FiniteSourceAcceptance
                FiniteSourceAcceptance(
                    { check(preparation.reconstruct(it)) },
                    check.permitsToleranceOptimum(),
                    acceptance?.objective?.let { score -> { sample -> score(preparation.reconstruct(sample)) } },
                    leafToleranceModel = if (numerical) {
                        linearSource?.leafToleranceModel(preparation, request.shape.optimize)
                    } else null,
                    leafInteriorModel = if (numerical && !request.shape.optimize) {
                        linearSource?.leafInteriorModel(preparation)
                    } else null,
                    unscaledAccept = acceptance?.unscaledAccept?.let { strict ->
                        { sample -> strict(preparation.reconstruct(sample)) }
                    },
                )
            },
            sourceInvocation = request.shape.sourceInvocation,
            sourceMapping = preparation.sourceMapping,
            sourceControls = request.sourceControls,
            numericalCompanionParams = numericalCompanions,
            numericalRepairCheck = numericalRepairCheck,
            optimalityGap = if (request.shape.optimize) {
                invocation?.let { sourceOptimalityGap(it, preparation) }
            } else null,
        ),
        FiniteExecutionCallbacks(
            onSample = { sample ->
                val lifted = preparation.reconstruct(sample)
                publicationCallbacks.onSample(lifted)
            },
            onImprovement = { improvement ->
                publicationCallbacks.onImprovement(
                    FiniteSolveImprovement(
                        preparation.reconstruct(improvement.sample),
                        improvement.workerLabel,
                        improvement.elapsedMs,
                        improvement.objective,
                    ),
                )
            },
        ),
    )
    return result(
        preparation,
        preparationElapsed,
        execution.reconstructed(
            preparation.reconstruct,
            request.shape.preparedPlan.finiteSourceMapping?.source ?: request.shape.finiteProblem,
            request.shape.linearObjective,
            preparation.sourceMapping,
        )
            .toSolveOutcome(preparation.sourceMapping?.objectiveAdjustment)
            .withPresolve(preparation.presolve?.let { stats ->
                val components = (execution as? FiniteExecutionResult.Completed)?.stats?.presolve?.components
                if (components == null) stats else stats.copy(components = components)
            }),
        (execution as? FiniteExecutionResult.Completed)?.nativeSourceResult,
        (execution as? FiniteExecutionResult.Completed)?.nativeSourceMinimum,
        (execution as? FiniteExecutionResult.Completed)?.completeSearchAdmitted,
        (execution as? FiniteExecutionResult.Completed)?.nativeObjectiveBound,
    ).also { result ->
        // A withheld result keeps the last published point, which need not be the one the engine scored.
        val kept = (result.outcome as? FiniteSolveOutcome.Completed)?.bestSample.takeIf { validation?.failed == true }
        result.bestScore = if (kept == null) (execution as? FiniteExecutionResult.Completed)?.bestScore
        else request.shape.callerObjective?.let {
            sourceScorer(it, mapping = null, frame = invocation?.request?.scoreFrame).evaluate(kept)
        }
        val mapping = preparation.sourceMapping
        if (!nominalOperands &&
            (mapping == null || (mapping.guarantees.objective && mapping.guarantees.reconstructability))
        ) {
            result.componentBound = (execution as? FiniteExecutionResult.Completed)?.componentBound?.let {
                mapping?.objectiveAdjustment?.sourceValue(it) ?: it
            }
        }
    }
}

// This result as witness evidence only: the searched view may miss source points, so exhausting or bounding it proves
// nothing about the source.
private fun FiniteSolveResult.withoutExhaustiveClaims(): FiniteSolveResult {
    val completed = outcome as? FiniteSolveOutcome.Completed ?: return this
    val verdict = when (completed.verdict) {
        FiniteSolveVerdict.UNSAT -> FiniteSolveVerdict.UNKNOWN
        FiniteSolveVerdict.OPTIMAL -> FiniteSolveVerdict.BEST_FOUND
        else -> return also { it.nativeObjectiveBound = null }
    }
    return FiniteSolveResult(preparation, preparationElapsed, FiniteSolveOutcome.Completed(
        verdict, completed.stats, completed.solutions, completed.bestSample, completed.elapsedMs,
    ).withTerminationReason(TerminationReason.RepresentationDeclined)).also {
        it.bindCompleteSearchAdmission(completeSearchAdmitted)
    }
}

// The source's optimality gap over the prepared objective: a working value reads in source units through the presolve
// adjustment and the linear source's objective scale. Null when the source closes bounds exactly or presolve does
// not preserve the objective's source value, and without a discrete coordinate, where the one leaf's relaxation
// decides the optimum and leaves no node for the gap to bound.
private fun sourceOptimalityGap(
    invocation: PreparedSourceInvocation,
    preparation: FinitePipelinePreparation,
): OptimalityGap? {
    val tolerance = invocation.source.semantics.effective.optimalityTolerance?.takeUnless { it.isExact } ?: return null
    // Engines already read a caller's score in source units.
    if (invocation.request.callerObjective != null) return OptimalityGap(tolerance)
    val objective = preparation.objective ?: return null
    if (preparation.problem.numIntVars == 0 && preparation.problem.numBoolVars == 0) return null
    val mapping = preparation.sourceMapping
    if (mapping != null && (!mapping.guarantees.objective || !mapping.guarantees.reconstructability)) return null
    val adjustment = mapping?.objectiveAdjustment ?: ObjectiveAdjustment()
    val perSourceUnit = (invocation.linearSource?.view?.objectiveScale ?: BigFraction.ONE).reciprocal()
    return OptimalityGap(tolerance, adjustment.scale * perSourceUnit, adjustment.offset * perSourceUnit,
        integral = objective.realCoefficientValues.all { it == 0.0 })
}

private fun FiniteSolveRequest.preparationRequest(
    stop: ExecutionControl,
): FinitePipelineRequest {
    val preparationStop =
        if (shape.sourceInvocation == null) presolveCancellation else presolveCancellation.includingStop(stop)
    val sourcePreparation = (sourceControls as? SourceFiniteControls.Backtrack)?.params?.let {
        it.lpConfig?.sourcePreparation ?: it.lpPlan.sourcePreparation
    } ?: lpConfig.sourcePreparation ?: LpSourcePreparation.ADMITTED
    val weighted = shape.preparedPlan.weightedClauses != null
    return FinitePipelineRequest(
        problem = shape.finiteProblem, componentPlan = shape.componentPlan, preparedPlan = shape.preparedPlan,
        engine = engine, objective = shape.linearObjective,
        presolveConfig = if (weighted) presolveConfig.forWeightedClauses() else presolveConfig,
        explicitPresolveConfig = explicitPresolveConfig,
        solutionSetSensitive = weighted || solutionSetSensitive ||
            (shape.sourceInvocation != null && operation == ExecutionOperation.ENUMERATE),
        cancellation = preparationStop,
        solveCancellation = stop,
        presolveBudget = presolveBudget, randomSeed = randomSeed,
        sourcePreparation = sourcePreparation,
        numericalLp = lpSolveContext.numericalDeductions,
        solutionCoverage = shape.callerObjective != null,
        lpTuning = executionOptions.tuning.lp,
    )
}

// A working gap bound reads in source-model units through the presolve [adjustment].
private fun FiniteExecutionResult.toSolveOutcome(adjustment: ObjectiveAdjustment? = null): FiniteSolveOutcome =
    when (this) {
        is FiniteExecutionResult.DryRun -> FiniteSolveOutcome.DryRun(heading, lines)

        is FiniteExecutionResult.Completed -> FiniteSolveOutcome.Completed(
            FiniteSolveVerdict.valueOf(verdict.name),
            stats,
            solutions,
            bestSample,
            elapsedMs,
            unboundedDirection,
            gapBound?.let(BigFraction::ofDouble)?.let { adjustment?.sourceValue(it) ?: it },
        ).withTerminationReason(terminationReason)
    }

private fun FiniteSolveOutcome.withPresolve(presolve: PresolveStats?): FiniteSolveOutcome = when (this) {
    is FiniteSolveOutcome.Completed -> FiniteSolveOutcome.Completed(
        verdict,
        stats.withPresolve(presolve),
        solutions,
        bestSample,
        elapsedMs,
        unboundedDirection,
        gapBound,
    ).withTerminationReason(terminationReason)

    else -> this
}

// This result over the source [problem]. An unbounded verdict stands only if its witness and ray, lifted through
// [reconstruct], still prove [objective] unbounded over [problem], exactly or within its declared tolerance; otherwise
// the witness remains a feasible assignment with no optimality proof.
private fun FiniteExecutionResult.reconstructed(
    reconstruct: (Sample) -> Sample,
    problem: Problem,
    objective: LinearObjective?,
    mapping: SourceMapping? = null,
): FiniteExecutionResult = when (this) {
    is FiniteExecutionResult.DryRun -> this

    is FiniteExecutionResult.Completed -> {
        val point = bestSample?.let(reconstruct)
        val direction = if (verdict == FiniteExecutionVerdict.UNBOUNDED && point != null && objective != null) {
            liftedDirection(reconstruct, point, mapping)?.takeIf { direction ->
                val policy = problem.semantics.effective.feasibilityTolerance
                if (policy == null || policy.isExact) problem.provesUnbounded(objective, point, direction)
                else problem.provesUnboundedWithinTolerance(objective, point, direction, policy)
            }
        } else {
            null
        }
        FiniteExecutionResult.Completed(
            if (verdict == FiniteExecutionVerdict.UNBOUNDED && direction == null) {
                FiniteExecutionVerdict.BEST_FOUND
            } else {
                verdict
            },
            stats,
            solutions,
            point,
            elapsedMs,
            direction,
            terminationReason = terminationReason,
            gapBound = gapBound,
        )
    }
}

// The difference of the two lifted assignments one step apart. The source check, not this lift, proves it a
// ray; a lift that moves a discrete value or loses the exact reals yields none. A float origin without exact reals
// lifts at its binary64 values.
private fun FiniteExecutionResult.Completed.liftedDirection(
    reconstruct: (Sample) -> Sample,
    point: Sample,
    mapping: SourceMapping? = null,
): List<BigFraction>? {
    val direction = unboundedDirection ?: return null
    if (mapping != null &&
        !mapping.stages.any { it.opaqueReconstruction } &&
        mapping.rebuild.touchesReals
    ) {
        val lifted = mapping.rebuild.liftDirection(
            realDirection = direction,
            numSourceReals = mapping.source.numRealVars,
            numSourceInts = mapping.source.numIntVars,
        ) ?: return null
        return if (lifted.second.all { it.isZero }) lifted.first else null
    }
    val origin = bestSample ?: return null
    val located = if (origin.exactReals == null) origin.exactly() ?: return null else origin
    val reals = checkNotNull(located.exactReals)
    if (direction.size != reals.size) return null
    val shifted = List(reals.size) { reals[it] + direction[it] }
    val stepped = reconstruct(
        origin.copy(reals = DoubleArray(shifted.size) { shifted[it].toDouble() }, exactReals = shifted),
    )
    val lifted = if (origin.exactReals == null) reconstruct(located) else point
    val from = lifted.exactReals ?: return null
    val to = stepped.exactReals ?: return null
    if (!stepped.bools.contentEquals(point.bools) || !stepped.ints.contentEquals(point.ints)) return null
    if (from.size != to.size) return null
    return List(from.size) { to[it] - from[it] }
}

private fun FiniteSolveRequest.interruptedReason(): TerminationReason = when {
    deadlineExceeded() || cancellation.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
    nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
    cancellation() -> TerminationReason.Cancelled
    else -> TerminationReason.BudgetExhausted
}
