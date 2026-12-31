package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveInvocation
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.presolve.preparationRefuted
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.presolve.remapWeightedClauses
import com.eignex.klause.presolve.writtenBool
import com.eignex.klause.presolve.writtenInt
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.bakeOptimizationRoot
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.nativePropagation
import com.eignex.klause.propagation.reusesBake
import com.eignex.klause.propagation.supportsPropagation
import com.eignex.klause.solver.execution.FinitePipelinePreparation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.default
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

internal class FinitePipelineRequest(
    val problem: Problem,
    val engine: FiniteEngine,
    val objective: LinearObjective? = null,
    val presolveConfig: PresolveConfig = PresolveConfig.DEFAULT,
    // True when the caller explicitly selected presolveConfig, preserving every enabled pass.
    val explicitPresolveConfig: Boolean = false,
    // Whether the caller needs the exact solution set rather than only one solution or optimum.
    val solutionSetSensitive: Boolean = false,
    val cancellation: ExecutionControl = ExecutionControl.Never,
    // The run's own stop, without the presolve allowance cancellation may carry. The bake that hands the
    // prepared model to the engine reads only this, so a spent allowance never leaves the engine a model
    // baked part way.
    val solveCancellation: ExecutionControl = cancellation,
    val presolveBudget: PresolveBudget? = null,
    val randomSeed: Long? = null,
    // Component ownership selected from the untransformed problem during routing.
    //
    // Preparation re-selects it whenever a source pass rewrote factors, so this is the plan for the model
    // as the frontend handed it over, not necessarily the one the engine is built from.
    componentPlan: ComponentPlan? = null,
    val preparedPlan: PreparedSourcePlan = if (componentPlan == null) {
        problem.prepareExecutionPlan(objective, preferFinite = true)
    } else {
        problem.preparedWithComponents(componentPlan, objective = objective)
    },
    val sourcePreparation: LpSourcePreparation = LpSourcePreparation.ADMITTED,
    // Whether presolve LP deductions accept float results within tolerances instead of exact certificates.
    val numericalLp: Boolean = false,
    // Whether reconstruction must reach every source solution, as a caller's score over the source requires. Presolve
    // then keeps only the reductions that hold for any score.
    val solutionCoverage: Boolean = false,
    val lpTuning: LpTuning = LpTuning.DEFAULT,
) {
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

// Owns finite-route presolve policy before a concrete engine is constructed.
internal object FinitePipeline {
    fun portfolioMix(engine: FiniteEngine): EngineMix = when (engine) {
        FiniteEngine.FIXED -> error("the fixed route does not execute through a portfolio")
        FiniteEngine.BACKTRACK -> EngineMix.BACKTRACK
        FiniteEngine.LOCAL_SEARCH -> EngineMix.LOCAL_SEARCH
        FiniteEngine.MIXED -> EngineMix.MIXED
        FiniteEngine.ALNS -> EngineMix.ALNS
    }

    fun prepare(request: FinitePipelineRequest): FinitePipelinePreparation =
        prepare(request, optionalEngineBake = false)

    fun prepare(
        request: FinitePipelineRequest,
        optionalEngineBake: Boolean,
    ): FinitePipelinePreparation = request.presolveConfig.withPassScope(request.cancellation, request.presolveBudget) {
        prepareScoped(request, optionalEngineBake, it)
    }

    private fun prepareScoped(
        request: FinitePipelineRequest,
        optionalEngineBake: Boolean,
        scoped: PresolveConfig,
    ): FinitePipelinePreparation {
        val start = TimeSource.Monotonic.markNow()
        val requestedConfig = if (request.engine.pureLocalSearch && !request.explicitPresolveConfig) {
            scoped.forLocalSearch()
        } else {
            scoped
        }
        val config = when (request.engine) {
            FiniteEngine.FIXED, FiniteEngine.BACKTRACK -> requestedConfig
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS ->
                requestedConfig.withoutAutomaticObjectiveSymmetry()
        }
        fun PresolveStats.describing(model: Problem, objective: LinearObjective?): PresolveStats = copy(
            effort = config.effortStats(request.presolveBudget, start.elapsedNow()),
            modelSignature = presolvedModelSignature(model, objective, infeasible),
        )
        fun unsearched(
            model: Problem,
            objective: LinearObjective?,
            mapping: SourceMapping,
            stats: PresolveStats,
        ): FinitePipelinePreparation = FinitePipelinePreparation(
            model, objective, { mapping.reconstructFrom(model, it) }, stats.describing(model, objective),
        ).also { it.sourceMapping = mapping }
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
                prepared.problem.replan(
                    request.preparedPlan,
                    prepared.problem.projectionsBy(request.preparedPlan.finiteProviders),
                    token,
                ).withPresolvedObjective(
                    prepared.objective ?: request.objective, request.preparedPlan.maximize, observation,
                )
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
            return unsearched(
                prepared.problem, prepared.objective ?: request.objective, mapping,
                prepared.snapshotStats(captureSignature = false),
            ).also { it.executionPlan = sourcePlan }
        }
        plan.requireFullFiniteProjection(prepared.problem)
        val objective = prepared.objective ?: request.objective
        val outcome = PresolvePipeline.run(
            prepared,
            objective,
            config,
            request.solutionSetSensitive,
            request.cancellation,
            request.randomSeed,
            plan.factorProjections,
            request.sourcePreparation,
            request.numericalLp,
            captureSourceSignature = false,
            lpTuning = request.lpTuning,
            optimizationRoot = objective != null || sourcePlan.weightedClauses != null,
            solveCancellation = request.solveCancellation,
            optionalMaterialization = optionalEngineBake,
        )
        val sourceToPresolved = sourceMapping?.then(outcome.mapping) ?: outcome.mapping
        var unsupportedModelPlan: PreparedSourcePlan? = null
        val searchModel = if (outcome.stats.infeasible) {
            outcome.problem
        } else {
            val model = if (outcome.changed) outcome.problem else outcome.reusableBake ?: request.problem
            val projections = (model as? BakedProblem)?.factorProjections
                ?.takeIf { it.providers === plan.factorProjections.providers }
                ?: plan.factorProjections.forEngineView(model)
            request.presolveBudget.observePreparation(
                PresolvePreparationStage.ENGINE_BAKE, PresolveLane.FINITE, model, request.solveCancellation,
                output = { it ?: model },
            ) { token, observation ->
                if (!projections.supportsPropagation) {
                    observation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                    unsupportedModelPlan = model.replan(request.preparedPlan, projections, token)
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
            return unsearched(
                outcome.problem, outcome.objective ?: objective, sourceToPresolved, outcome.stats,
            ).also { if (unsupportedModelPlan != null) it.executionPlan = unsupportedModelPlan }
        }
        val weighted = request.preparedPlan.weightedClauses
        // Remap soft clauses against proven hard pins and equivalences before eliminated columns are pinned.
        val remappedWeighted = if (weighted != null && !outcome.stats.infeasible && searchModel is BakedProblem) {
            remapWeightedClauses(weighted, searchModel, outcome.mapping, request.solveCancellation) ?: run {
                val projections = searchModel.projectionsBy(request.preparedPlan.finiteProviders)
                val cancelledPlan = searchModel.replan(request.preparedPlan, projections, request.solveCancellation)
                return unsearched(
                    outcome.problem, outcome.objective ?: objective, sourceToPresolved, outcome.stats,
                ).also { it.executionPlan = cancelledPlan }
            }
        } else {
            weighted
        }
        // Reconstruction overwrites an eliminated column, so its value in the engine's model never reaches the score.
        val bakedModel = if (request.solutionCoverage && searchModel is BakedProblem) {
            searchModel.withRebuiltColumnsPinned(outcome.mapping)
        } else {
            searchModel
        }
        val pinned = bakedModel !== searchModel
        val activeWeighted = remappedWeighted ?: sourcePlan.weightedClauses
        val componentSelection = if (optionalEngineBake || outcome.stats.infeasible) null else {
            (bakedModel as? BakedProblem)?.factorProjections
                ?: plan.factorProjections.forEngineView(bakedModel)
        }
        val layout = componentSelection?.independentLayout(
            request.solveCancellation, request.presolveBudget, PresolveLane.FINITE, activeWeighted,
        )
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
            if (remappedWeighted != null && remappedWeighted !== weighted) {
                request.preparedPlan.withWeightedClauses(remappedWeighted)
            } else {
                request.preparedPlan
            }
        } else {
            val model = requireNotNull(finiteModel as? BakedProblem)
            val projections = model.projectionsBy(request.preparedPlan.finiteProviders)
            request.presolveBudget.observePreparation(
                PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.FINITE, model, request.solveCancellation,
            ) { token, observation ->
                model.replan(
                    request.preparedPlan,
                    projections,
                    token,
                    remappedWeighted ?: request.preparedPlan.sourceWeightedClauses,
                ).withPresolvedObjective(outcome.objective ?: objective, request.preparedPlan.maximize, observation)
            }
        }
        val finalObjective = outcome.objective ?: objective
        return FinitePipelinePreparation(
            problem = finiteModel,
            objective = finalObjective,
            reconstruct = if (mapping === outcome.mapping) outcome.reconstruct
            else { sample -> mapping.reconstructFrom(finiteModel, sample) },
            presolve = outcome.stats.describing(finiteModel, finalObjective)
                .copy(components = layout?.stats),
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

private val PreparedSourcePlan.finiteProviders: FactorProjectionProviders
    get() = factorProjections?.providers ?: FactorProjectionProviders.default()

private fun Problem.projectionsBy(providers: FactorProjectionProviders): PreparedFactorProjections =
    (this as? BakedProblem)?.factorProjections?.takeIf { it.providers === providers } ?: providers.prepare(this)

// The plan for this rewrite of the source of binding.
private fun Problem.replan(
    binding: PreparedSourcePlan,
    projections: PreparedFactorProjections,
    cancellation: ExecutionControl,
    weightedClauses: WeightedClauseSource? = binding.sourceWeightedClauses,
): PreparedSourcePlan = prepareExecutionPlan(
    original = requireNotNull(binding.sourceModel),
    objective = binding.workingLinearObjective,
    maximize = binding.maximize,
    preferFinite = true,
    providers = projections.providers,
    projections = projections,
    cancellation = cancellation,
).retainingLinearSource(binding).retainingWeightedClauses(binding, weightedClauses).retainingCallerScore(binding)

private fun PreparedSourcePlan.withPresolvedObjective(
    objective: LinearObjective?,
    maximize: Boolean,
    observation: PresolveInvocation?,
): PreparedSourcePlan = withWorkingLinearObjective(objective?.let { if (maximize) it.negated() else it }).also {
    if (it.decline == PreparedPlanDecline.RESOURCE) observation.preparationInterrupted()
}

private fun PreparedSourcePlan.retainingWeightedClauses(
    sourcePlan: PreparedSourcePlan,
    weightedClauses: WeightedClauseSource?,
): PreparedSourcePlan = if (decline != null) {
    this
} else {
    weightedClauses?.let {
        withWeightedClauses(it, sourcePlan.workingLinearObjective, sourcePlan.objective)
    } ?: this
}
