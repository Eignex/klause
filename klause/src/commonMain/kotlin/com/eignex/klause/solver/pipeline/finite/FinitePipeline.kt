package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.presolve.preparationRefuted
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.presolve.writtenBool
import com.eignex.klause.presolve.writtenInt
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.bakeOptimizationRoot
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.reusesBake
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.finiteLinear
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.retainingLinearSource
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import kotlin.time.Duration
import kotlin.time.TimeSource

/** Inputs the finite orchestration layer needs before selecting and constructing an engine. */
class FinitePipelineRequest(
    /** Source finite model to prepare. */
    val problem: Problem,
    /** Finite route selected by the caller. */
    val engine: FiniteEngine,
    /** Objective to preserve through presolve, or null for satisfiability. */
    val objective: LinearObjective? = null,
    /** Presolve configuration requested by the caller. */
    val presolveConfig: PresolveConfig = PresolveConfig.DEFAULT,
    /** True when the caller explicitly selected [presolveConfig], preserving every enabled pass. */
    val explicitPresolveConfig: Boolean = false,
    /** Whether the caller needs the exact solution set rather than only one solution or optimum. */
    val solutionSetSensitive: Boolean = false,
    /** ExecutionControl shared by preparation and the eventual solve. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
    /**
     * The run's own stop, without the presolve allowance [cancellation] may carry. The bake that hands the
     * prepared model to the engine reads only this, so a spent allowance never leaves the engine a model
     * baked part way.
     */
    val solveCancellation: ExecutionControl = cancellation,
    /** Optional budget allocated to the presolve phase. */
    val presolveBudget: PresolveBudget? = null,
    /** Entering-column policy used by zero-objective LP solves during finite presolve. */
    val zeroObjectivePricing: LpZeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
    /** Tie-breaking seed used by LP pricing during finite presolve. */
    val randomSeed: Long? = null,
    /**
     * Component ownership selected from the untransformed [problem] during routing.
     *
     * Preparation re-selects it whenever a source pass rewrote factors, so this is the plan for the model
     * as the frontend handed it over, not necessarily the one the engine is built from.
     */
    componentPlan: ComponentPlan? = null,
    /** Shared source plan from routing, or captured here for direct finite callers. */
    val preparedPlan: PreparedSourcePlan = if (componentPlan == null) {
        problem.prepareExecutionPlan(objective, preferFinite = true)
    } else {
        problem.preparedWithComponents(componentPlan, objective = objective)
    },
    /** Source-template policy shared by finite presolve and the consuming LP engines. */
    val sourcePreparation: LpSourcePreparation = LpSourcePreparation.ADMITTED,
    /** Whether presolve LP deductions accept float results within tolerances instead of exact certificates. */
    val numericalLp: Boolean = false,
    /**
     * Whether reconstruction must reach every source solution, as a caller's score over the source requires. Presolve
     * then keeps only the reductions that hold for any score.
     */
    val solutionCoverage: Boolean = false,
) {
    /** Finite projection data selected by [preparedPlan]. */
    val componentPlan: ComponentPlan = requireNotNull(preparedPlan.execution.finiteLinear) {
        "finite preparation requires a finite/linear source plan"
    }.ownership

    init {
        require(preparedPlan.model === problem) { "finite request and plan must retain the same canonical model" }
        require(componentPlan == null || componentPlan === this.componentPlan) {
            "finite request and plan must retain the same component ownership"
        }
    }
}

/** The finite model handed from policy to a concrete search engine. */
class FinitePipelinePreparation(
    /** Prepared model, or the canonical model when presolve returned a terminal infeasibility. */
    val problem: Problem,
    /** Objective re-fitted to [problem], or null for satisfiability. */
    val objective: LinearObjective?,
    /** Lifts a prepared-model assignment to the source model. */
    val reconstruct: (Sample) -> Sample,
    /** Preparation statistics, retained even when every analysis is empty. */
    val presolve: PresolveStats?,
    /** Time spent baking the source problem before this preparation began. */
    val constructionBakeElapsed: Duration = Duration.ZERO,
) {
    internal var sourceMapping: SourceMapping? = null
    internal var executionPlan: PreparedSourcePlan? = null
    internal var layout: IndependentLayout? = null

    internal fun executableProblem(): BakedProblem = requireNotNull(problem as? BakedProblem) {
        "a nonterminal finite preparation must produce a BakedProblem"
    }
}

/** Owns finite-route presolve policy before a concrete engine is constructed. */
object FinitePipeline {
    /** Portfolio composition selected for a finite route that does not use the fixed search annotation. */
    fun portfolioMix(engine: FiniteEngine): EngineMix = when (engine) {
        FiniteEngine.FIXED -> error("the fixed route does not execute through a portfolio")
        FiniteEngine.BACKTRACK -> EngineMix.BACKTRACK
        FiniteEngine.LOCAL_SEARCH -> EngineMix.LOCAL_SEARCH
        FiniteEngine.MIXED -> EngineMix.MIXED
        FiniteEngine.ALNS -> EngineMix.ALNS
    }

    /** Apply finite-route presolve policy and return the model ready for engine construction. */
    fun prepare(request: FinitePipelineRequest): FinitePipelinePreparation =
        prepare(request, optionalEngineBake = false)

    internal fun prepare(
        request: FinitePipelineRequest,
        optionalEngineBake: Boolean,
    ): FinitePipelinePreparation {
        val start = TimeSource.Monotonic.markNow()
        val requestedConfig = if (request.engine.pureLocalSearch && !request.explicitPresolveConfig) {
            request.presolveConfig.forLocalSearch()
        } else {
            request.presolveConfig
        }
        val config = when (request.engine) {
            FiniteEngine.FIXED, FiniteEngine.BACKTRACK -> requestedConfig
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS ->
                requestedConfig.withoutAutomaticObjectiveSymmetry()
        }
        // Source-safe presolve is the one phase before the plan, shared with the open lane. Running it
        // here and handing the result on is what keeps `PresolvePipeline.run` from repeating it.
        val prepared = PresolvePipeline.prepareSource(
            request.problem,
            config,
            request.objective,
            request.solutionSetSensitive,
            request.cancellation,
            request.presolveBudget,
            finiteLane = true,
            solutionCoverage = request.solutionCoverage,
        )
        // A source rewrite moves factor ownership with the factors, so the routing plan does not index the
        // model the engine is built from; an untouched model keeps the plan routing already built.
        val sourcePlan = if (prepared.changed) {
            request.presolveBudget.observePreparation(
                PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.FINITE, prepared.problem,
                request.solveCancellation,
            ) { token, observation ->
                prepared.problem.prepareExecutionPlan(
                    original = requireNotNull(request.preparedPlan.sourceModel),
                    objective = request.preparedPlan.workingLinearObjective,
                    maximize = request.preparedPlan.maximize,
                    preferFinite = true,
                    providers = request.preparedPlan.factorProjections?.providers ?: FactorProjectionProviders.Default,
                    cancellation = token,
                ).retainingLinearSource(request.preparedPlan)
                    .retainingWeightedClauses(request.preparedPlan)
                    .retainingCallerScore(request.preparedPlan)
                    .withWorkingLinearObjective(
                        (prepared.objective ?: request.objective)?.let {
                            if (request.preparedPlan.maximize) it.negated() else it
                        },
                    ).also {
                        if (it.decline == PreparedPlanDecline.RESOURCE) observation.preparationInterrupted()
                    }
            }
        } else {
            request.preparedPlan
        }
        val sourceMapping = request.preparedPlan.finiteSourceMapping
        val plan = sourcePlan.componentPlan
        if (sourcePlan.decline == PreparedPlanDecline.RESOURCE ||
            plan == null ||
            (!prepared.infeasible && !plan.factorProjections.supportsPropagation)
        ) {
            val mapping = sourceMapping?.then(prepared.mapping) ?: prepared.mapping
            val preparedObjective = prepared.objective ?: request.objective
            return FinitePipelinePreparation(
                prepared.problem,
                preparedObjective,
                { mapping.reconstructFrom(prepared.problem, it) },
                prepared.snapshotStats(captureSignature = false).copy(
                    effort = config.effortStats(request.presolveBudget, start.elapsedNow()),
                    modelSignature = presolvedModelSignature(prepared.problem, preparedObjective, prepared.infeasible),
                ),
            ).also {
                it.sourceMapping = mapping
                it.executionPlan = sourcePlan
            }
        }
        plan.requireFullFiniteProjection(prepared.problem)
        val objective = prepared.objective ?: request.objective
        val outcome = PresolvePipeline.run(
            prepared,
            objective,
            config,
            request.solutionSetSensitive,
            request.cancellation,
            request.zeroObjectivePricing,
            request.randomSeed,
            plan.factorProjections,
            request.sourcePreparation,
            request.numericalLp,
            captureSourceSignature = false,
        )
        val sourceToPresolved = sourceMapping?.then(outcome.mapping) ?: outcome.mapping
        var unsupportedModelPlan: PreparedSourcePlan? = null
        val searchModel = if (outcome.stats.infeasible) {
            outcome.problem
        } else {
            val model = if (outcome.changed) outcome.problem else request.problem
            val projections = (model as? BakedProblem)?.factorProjections
                ?.takeIf { it.providers === plan.factorProjections.providers }
                ?: plan.factorProjections.forEngineView(model)
            request.presolveBudget.observePreparation(
                PresolvePreparationStage.ENGINE_BAKE, PresolveLane.FINITE, model, request.solveCancellation,
                output = { it ?: model },
            ) { token, observation ->
                if (!projections.supportsPropagation) {
                    observation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                    unsupportedModelPlan = model.prepareExecutionPlan(
                        original = requireNotNull(request.preparedPlan.sourceModel),
                        objective = request.preparedPlan.workingLinearObjective,
                        maximize = request.preparedPlan.maximize,
                        preferFinite = true,
                        providers = projections.providers,
                        projections = projections,
                        cancellation = token,
                    ).retainingLinearSource(request.preparedPlan)
                        .retainingWeightedClauses(request.preparedPlan)
                        .retainingCallerScore(request.preparedPlan)
                    return@observePreparation null
                }
                val reuse = model is BakedProblem && model.reusesBake(projections.providers, projections)
                if (optionalEngineBake && !reuse &&
                    request.presolveBudget?.admitsRootConstruction(
                        model, token, nativeWatches = projections.nativePropagation,
                    ) == false
                ) {
                    observation.preparationInterrupted()
                    return@observePreparation null
                }
                val baked = if (objective == null && sourcePlan.weightedClauses == null) {
                    model.bake(projections, token)
                } else {
                    model.bakeOptimizationRoot(projections, token)
                }
                if (baked.baked is PropagationResult.Unsat) observation.preparationRefuted()
                baked
            }
        }
        if (searchModel == null) {
            val preparedObjective = outcome.objective ?: objective
            return FinitePipelinePreparation(
                outcome.problem,
                preparedObjective,
                { sourceToPresolved.reconstructFrom(outcome.problem, it) },
                outcome.stats.copy(
                    effort = config.effortStats(request.presolveBudget, start.elapsedNow()),
                    modelSignature = presolvedModelSignature(
                        outcome.problem, preparedObjective, outcome.stats.infeasible,
                    ),
                ),
            ).also {
                it.sourceMapping = sourceToPresolved
                if (unsupportedModelPlan != null) it.executionPlan = unsupportedModelPlan
            }
        }
        // Reconstruction overwrites an eliminated column, so its value in the engine's model never reaches the score.
        val bakedModel = if (request.solutionCoverage && searchModel is BakedProblem) {
            searchModel.withRebuiltColumnsPinned(outcome.mapping)
        } else {
            searchModel
        }
        val pinned = bakedModel !== searchModel
        val layout = if (optionalEngineBake || outcome.stats.infeasible) null else {
            val selection = (bakedModel as? BakedProblem)?.factorProjections
                ?: plan.factorProjections.forEngineView(bakedModel)
            selection.independentLayout(request.solveCancellation, request.presolveBudget, PresolveLane.FINITE)
        }
        val finiteModel = bakedModel
        // A no-op presolve retains the unbaked model. A source rewrite still needs to lift the engine's witness.
        val rebindMapping = (sourceMapping != null || pinned) && sourceToPresolved.target !== finiteModel
        val mapping = if (rebindMapping) {
            sourceToPresolved.then(
                SourceMapping(sourceToPresolved.target, finiteModel, TransformationGuarantees.IDENTITY),
            )
        } else {
            sourceToPresolved
        }
        val sameCoordinatesAndFactors = finiteModel.numBoolVars == request.problem.numBoolVars &&
            finiteModel.numIntVars == request.problem.numIntVars &&
            finiteModel.numRealVars == request.problem.numRealVars &&
            finiteModel.numFactors == request.problem.numFactors &&
            finiteModel.factors.indices.all { finiteModel.factors[it] === request.problem.factors[it] }
        val executionPlan = if (outcome.stats.infeasible || sameCoordinatesAndFactors) {
            request.preparedPlan
        } else {
            val model = requireNotNull(finiteModel as? BakedProblem)
            val providers = request.preparedPlan.factorProjections?.providers ?: FactorProjectionProviders.Default
            val projections = model.factorProjections?.takeIf { it.providers === providers } ?: providers.prepare(model)
            request.presolveBudget.observePreparation(
                PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.FINITE, model, request.solveCancellation,
            ) { token, observation ->
                model.prepareExecutionPlan(
                    original = requireNotNull(request.preparedPlan.sourceModel),
                    objective = request.preparedPlan.workingLinearObjective,
                    maximize = request.preparedPlan.maximize,
                    preferFinite = true,
                    providers = providers,
                    projections = projections,
                    cancellation = token,
                ).retainingLinearSource(request.preparedPlan)
                    .retainingWeightedClauses(request.preparedPlan)
                    .retainingCallerScore(request.preparedPlan)
                    .withWorkingLinearObjective(
                        (outcome.objective ?: objective)?.let {
                            if (request.preparedPlan.maximize) it.negated() else it
                        },
                    ).also {
                        if (it.decline == PreparedPlanDecline.RESOURCE) observation.preparationInterrupted()
                    }
            }
        }
        val finalObjective = outcome.objective ?: objective
        return FinitePipelinePreparation(
            problem = finiteModel,
            objective = finalObjective,
            reconstruct = if (mapping === outcome.mapping) outcome.reconstruct
            else { sample -> mapping.reconstructFrom(finiteModel, sample) },
            presolve = outcome.stats.copy(
                effort = config.effortStats(request.presolveBudget, start.elapsedNow()),
                modelSignature = presolvedModelSignature(finiteModel, finalObjective, outcome.stats.infeasible),
                components = layout?.stats,
            ),
            constructionBakeElapsed = (request.problem as? BakedProblem)?.bakeElapsed ?: Duration.ZERO,
        ).also {
            it.sourceMapping = mapping
            it.executionPlan = executionPlan
            it.layout = layout
        }
    }
}

private fun BakedProblem.withRebuiltColumnsPinned(mapping: SourceMapping): BakedProblem {
    if (mapping.stages.any { it.opaqueReconstruction }) return this
    val bools = Bits(numBoolVars)
    val ints = Bits(numIntVars)
    for (step in mapping.rebuild.steps) {
        // A repair keeps the value search chose when its clause holds.
        if (step is RebuildStep.RepairClause) return this
        if (step.writtenBool >= 0) bools.set(step.writtenBool)
        if (step.writtenInt >= 0) ints.set(step.writtenInt)
    }
    for (factor in factors) {
        for (variable in factor.boolVars) bools.clear(variable)
        for (variable in factor.intVars) ints.clear(variable)
    }
    val freeBools = bools.toIntArray()
    val freeInts = ints.toIntArray()
    if (freeBools.isEmpty() && freeInts.isEmpty()) return this
    return BakedProblem.withPinnedColumns(this, freeBools, freeInts)
}

private fun PreparedSourcePlan.retainingWeightedClauses(sourcePlan: PreparedSourcePlan): PreparedSourcePlan =
    sourcePlan.sourceWeightedClauses?.let {
        withWeightedClauses(it, sourcePlan.workingLinearObjective, sourcePlan.objective)
    } ?: this
