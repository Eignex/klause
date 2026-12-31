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
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.retainingLinearSource
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import kotlin.time.Duration
import kotlin.time.TimeSource

// Owns finite-route presolve policy before a concrete engine is constructed.
internal object FinitePipeline {
    fun portfolioMix(engine: FiniteEngine): EngineMix = when (engine) {
        FiniteEngine.FIXED -> error("the fixed route does not execute through a portfolio")
        FiniteEngine.BACKTRACK -> EngineMix.BACKTRACK
        FiniteEngine.LOCAL_SEARCH -> EngineMix.LOCAL_SEARCH
        FiniteEngine.MIXED -> EngineMix.MIXED
        FiniteEngine.ALNS -> EngineMix.ALNS
    }

    fun prepare(
        problem: Problem,
        engine: FiniteEngine,
        objective: LinearObjective? = null,
        presolveConfig: PresolveConfig = PresolveConfig.DEFAULT,
        explicitPresolveConfig: Boolean = false,
        solutionSetSensitive: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
        // The engine bake must outlive the presolve allowance.
        solveCancellation: ExecutionControl = cancellation,
        presolveBudget: PresolveBudget? = null,
        randomSeed: Long? = null,
        preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(objective, preferFinite = true),
        sourcePreparation: LpSourcePreparation = LpSourcePreparation.ADMITTED,
        numericalLp: Boolean = false,
        solutionCoverage: Boolean = false,
        lpTuning: LpTuning = LpTuning.DEFAULT,
        optionalEngineBake: Boolean = false,
    ): FinitePipelinePreparation {
        requireNotNull(preparedPlan.componentPlan) { "finite preparation requires a finite/linear source plan" }
        require(preparedPlan.model === problem) { "finite request and plan must retain the same canonical model" }
        val start = TimeSource.Monotonic.markNow()
        val requestedConfig = if (engine.pureLocalSearch && !explicitPresolveConfig) {
            presolveConfig.forLocalSearch()
        } else {
            presolveConfig
        }
        val config = when (engine) {
            FiniteEngine.FIXED, FiniteEngine.BACKTRACK -> requestedConfig
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS ->
                requestedConfig.withoutAutomaticObjectiveSymmetry()
        }
        fun PresolveStats.describing(model: Problem, objective: LinearObjective?): PresolveStats = copy(
            effort = config.effortStats(presolveBudget, start.elapsedNow()),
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
            problem,
            config,
            objective,
            solutionSetSensitive,
            cancellation,
            presolveBudget,
            finiteLane = true,
            solutionCoverage = solutionCoverage,
        )
        val preparedObjective = prepared.objective ?: objective
        // A source rewrite moves factor ownership with the factors, so the routing plan does not index the
        // model the engine is built from; an untouched model keeps the plan routing already built.
        val sourcePlan = if (prepared.changed) {
            presolveBudget.observePreparation(
                PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.FINITE, prepared.problem,
                solveCancellation,
            ) { token, observation ->
                prepared.problem.replan(
                    preparedPlan,
                    prepared.problem.projectionsBy(preparedPlan.finiteProviders),
                    token,
                ).withPresolvedObjective(
                    preparedObjective, preparedPlan.maximize, observation,
                )
            }
        } else {
            preparedPlan
        }
        val sourceMapping = preparedPlan.finiteSourceMapping
        val plan = sourcePlan.componentPlan
        if (sourcePlan.decline == PreparedPlanDecline.RESOURCE ||
            plan == null ||
            (!prepared.infeasible && !plan.factorProjections.supportsPropagation)
        ) {
            val mapping = sourceMapping?.then(prepared.mapping) ?: prepared.mapping
            return unsearched(
                prepared.problem, preparedObjective, mapping,
                prepared.snapshotStats(captureSignature = false),
            ).also { it.executionPlan = sourcePlan }
        }
        plan.requireFullFiniteProjection(prepared.problem)
        val outcome = PresolvePipeline.run(
            prepared,
            preparedObjective,
            config,
            solutionSetSensitive,
            cancellation,
            randomSeed,
            plan.factorProjections,
            sourcePreparation,
            numericalLp,
            captureSourceSignature = false,
            lpTuning = lpTuning,
            optimizationRoot = preparedObjective != null || sourcePlan.weightedClauses != null,
            solveCancellation = solveCancellation,
            optionalMaterialization = optionalEngineBake,
        )
        val finalObjective = outcome.objective ?: preparedObjective
        val sourceToPresolved = sourceMapping?.then(outcome.mapping) ?: outcome.mapping
        var unsupportedModelPlan: PreparedSourcePlan? = null
        val searchModel = if (outcome.stats.infeasible) {
            outcome.problem
        } else {
            val model = if (outcome.changed) outcome.problem else outcome.reusableBake ?: problem
            val projections = (model as? BakedProblem)?.factorProjections
                ?.takeIf { it.providers === plan.factorProjections.providers }
                ?: plan.factorProjections.forEngineView(model)
            presolveBudget.observePreparation(
                PresolvePreparationStage.ENGINE_BAKE, PresolveLane.FINITE, model, solveCancellation,
                output = { it ?: model },
            ) { token, observation ->
                if (!projections.supportsPropagation) {
                    observation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                    unsupportedModelPlan = model.replan(preparedPlan, projections, token)
                    return@observePreparation null
                }
                val reuse = model is BakedProblem && model.reusesBake(projections.providers, projections)
                if (optionalEngineBake && !reuse &&
                    presolveBudget?.admitsRootConstruction(
                        model, token, nativeWatches = projections.nativePropagation,
                    ) == false
                ) {
                    observation.preparationInterrupted()
                    return@observePreparation null
                }
                val baked = if (preparedObjective == null && sourcePlan.weightedClauses == null) {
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
                outcome.problem, finalObjective, sourceToPresolved, outcome.stats,
            ).also { if (unsupportedModelPlan != null) it.executionPlan = unsupportedModelPlan }
        }
        val weighted = preparedPlan.weightedClauses
        // Remap soft clauses against proven hard pins and equivalences before eliminated columns are pinned.
        val remappedWeighted = if (weighted != null && !outcome.stats.infeasible && searchModel is BakedProblem) {
            remapWeightedClauses(weighted, searchModel, outcome.mapping, solveCancellation) ?: run {
                val projections = searchModel.projectionsBy(preparedPlan.finiteProviders)
                val cancelledPlan = searchModel.replan(preparedPlan, projections, solveCancellation)
                return unsearched(
                    outcome.problem, finalObjective, sourceToPresolved, outcome.stats,
                ).also { it.executionPlan = cancelledPlan }
            }
        } else {
            weighted
        }
        // Reconstruction overwrites an eliminated column, so its value in the engine's model never reaches the score.
        val bakedModel = if (solutionCoverage && searchModel is BakedProblem) {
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
            solveCancellation, presolveBudget, PresolveLane.FINITE, activeWeighted,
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
        val sameCoordinatesAndFactors = finiteModel.numBoolVars == problem.numBoolVars &&
            finiteModel.numIntVars == problem.numIntVars &&
            finiteModel.numRealVars == problem.numRealVars &&
            finiteModel.numFactors == problem.numFactors &&
            finiteModel.factors.indices.all { finiteModel.factors[it] === problem.factors[it] }
        val executionPlan = if (outcome.stats.infeasible || sameCoordinatesAndFactors) {
            if (remappedWeighted != null && remappedWeighted !== weighted) {
                preparedPlan.withWeightedClauses(remappedWeighted)
            } else {
                preparedPlan
            }
        } else {
            val model = requireNotNull(finiteModel as? BakedProblem)
            val projections = model.projectionsBy(preparedPlan.finiteProviders)
            presolveBudget.observePreparation(
                PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.FINITE, model, solveCancellation,
            ) { token, observation ->
                model.replan(
                    preparedPlan,
                    projections,
                    token,
                    remappedWeighted ?: preparedPlan.sourceWeightedClauses,
                ).withPresolvedObjective(finalObjective, preparedPlan.maximize, observation)
            }
        }
        return FinitePipelinePreparation(
            problem = finiteModel,
            objective = finalObjective,
            reconstruct = if (mapping === outcome.mapping) outcome.reconstruct
            else { sample -> mapping.reconstructFrom(finiteModel, sample) },
            presolve = outcome.stats.describing(finiteModel, finalObjective)
                .copy(components = layout?.stats),
            constructionBakeElapsed = (problem as? BakedProblem)?.bakeElapsed ?: Duration.ZERO,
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
