package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.InvariantNetworkPreparation
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchPreparation
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.SharedPropagationIndexes
import com.eignex.klause.propagation.nativePropagation
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.ConcurrentObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.SourcePlanView
import com.eignex.klause.solver.search.SharedRootLpPoint
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.suppressing
import com.eignex.util.concurrent.Mutex

/**
 * Builds portfolio worker lists for caller-controlled execution. Each worker is bound to one finite source
 * invocation and its own execution assumptions.
 */
object PortfolioBuilder {
    /**
     * Composes [scenario] and materialises its arms over [problem], classified as [profile].
     *
     * [objective] is what every optimising worker minimises, null for satisfaction. An objective other than a
     * [LinearObjective] is minimised by its score and needs a scenario of [Kind.COP]. Its workers share one guard, so
     * they call it one at a time unless it is a [ConcurrentObjective]. The curated pool then leaves out the arms that
     * bound, ratchet or steer by a linear row, and an explicit pool that names one is rejected with a
     * `PipelineConfigException`.
     *
     * [lsObjective] is an optional per-move gradient view of a linear objective for local-search workers. Workers
     * call [onEvent] concurrently, so it must be thread-safe and cheap.
     */
    @Suppress("TooGenericExceptionCaught")
    fun build(
        problem: BakedProblem,
        scenario: PortfolioScenario,
        objective: Objective? = null,
        lsObjective: IncrementalObjective? = null,
        definitionalSweep: DefinitionalSweep? = null,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
        profile: ProblemProfile = problemProfileOf(problem, scenario.kind == Kind.COP),
    ): List<PortfolioWorker> {
        val scorer = scorerOf(objective, lsObjective, scenario.kind)
        val binding = runtimeBinding(problem, scorer?.objective ?: objective)
        val factories = armFactories(
            problem, scenario, binding, objective as? LinearObjective, lsObjective, definitionalSweep, onEvent, profile,
            scorer = scorer,
        )
        val primary = factories.filter { it.descriptor?.standbyForLp != true }
        val standby = if (scenario.cores > 1) {
            factories.filter { it.descriptor?.standbyForLp == true }
        } else {
            emptyList()
        }
        val single = scenario.automaticLocalSearch && profile.problemClass == ProblemClass.Continuous &&
            primary.size == 1
        val primaryCount = if (single) 1 else maxOf(primary.size, scenario.cores)
        val totalCount = primaryCount + standby.size
        val workers = ArrayList<PortfolioWorker>(totalCount)
        try {
            repeat(totalCount) { index ->
                val factory = if (index < primaryCount) primary[index % primary.size] else standby[index - primaryCount]
                val slot = PortfolioWorkerSlot(
                    index, scenario.seed, ExecutionControl.Never, scenario.nodeBudget, totalCount, emptySet(),
                )
                workers += factory.materialize(binding.preparedPlan, slot)
            }
            return workers
        } catch (failure: Throwable) {
            for (worker in workers.asReversed()) failure.suppressing { worker.close() }
            throw failure
        }
    }

    // A caller that composes a pool without a solve request leaves the arithmetic to the model: under a positive
    // feasibility tolerance every arm decides within it, and accepts the real points it accepts. A numerical scenario
    // already carries both from its request.
    private fun PortfolioScenario.inArithmeticOf(problem: BakedProblem): PortfolioScenario =
        if (numericalLp || !problem.semantics.relaxesFeasibility) this
        else copy(
            numericalLp = true,
            toleranceCheck = toleranceCheck ?: capturedRealAcceptance(problem, ExecutionControl.Never),
        )

    // The one scorer a pool shares, or null for an objective its arms read as a linear row.
    private fun scorerOf(objective: Objective?, lsObjective: IncrementalObjective?, kind: Kind): ObjectiveScorer? {
        if (objective == null || objective is LinearObjective) return null
        require(kind == Kind.COP) { "Kind.CSP has no objective to minimize; a caller's score needs Kind.COP" }
        require(lsObjective == null) {
            "lsObjective guides a LinearObjective; an objective known by its score implements IncrementalObjective"
        }
        return ObjectiveScorer.of(objective)
    }

    @InternalKlauseApi
    @Suppress("LongParameterList")
    fun armFactories(
        problem: BakedProblem,
        scenario: PortfolioScenario,
        binding: EngineInvocation,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective? = null,
        definitionalSweep: DefinitionalSweep? = null,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
        profile: ProblemProfile = problemProfileOf(problem, scenario.kind == Kind.COP),
        sourceHints: ((Set<ExecutionStrategy>) -> PreparedSourceHints?)? = null,
        weightedSource: WeightedClauseSource? = null,
        weightedCancellation: ExecutionControl = ExecutionControl.Never,
        scorer: ObjectiveScorer? = null,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
    ): List<PortfolioArmFactory> {
        val observe: (String, WorkerEligibility) -> Unit = { recipe, eligibility ->
            onEvent?.invoke("portfolio", SearchEvent.WorkerAdmission(recipe, eligibility.admitted,
                eligibility.requirements.toString(), eligibility.declines))
        }
        val effectiveScenario = scenario.inArithmeticOf(problem)
        val relaxation = effectiveScenario.relaxation
        val facts = ProblemFacts.of(
            problem, profile, relaxation, objective, weightedSource, scorer, observe,
        )
        val plan = PortfolioComposition.plan(effectiveScenario, facts)
        if (weightedSource == null && scenario.btPool != null &&
            plan.arms.any { it is BacktrackWorkerConfig && it.arm == BacktrackArm.CoreGuided } &&
            (objective == null || !CoreGuidedSearch.admits(problem, objective))
        ) {
            pipelineConfigError(
                "bt-arm: core-guided requires a Boolean or integer objective on a model without real variables. " +
                    "Integer costs require exact feasibility and closed source bounds.",
            )
        }
        val configs = plan.arms
        val standbyConfigs = if (scenario.cores > 1) plan.standbyArms else emptyList()
        require(!scenario.earlyCoreAdmission || configs.any { it is CoreGuidedWorkerConfig }) {
            "core-early requires a roster that seats an eligible Boolean objective core worker"
        }
        val strategies = configs.map { it.strategy }.filter { it != ExecutionStrategy.COMPLETE }.toSet()
        val deferredHints = scenario.engine == EngineMix.MIXED &&
            strategies.isNotEmpty() && weightedSource == null && sourceHints != null
        val viewsProvider = lazy(LazyThreadSafetyMode.SYNCHRONIZED) {
            if (strategies.isEmpty() || weightedSource != null) null else sourceHints?.invoke(strategies)
        }
        if (!deferredHints) viewsProvider.value.let {}
        fun selectedSweep(): DefinitionalSweep? = viewsProvider.value?.sweep ?: definitionalSweep
        fun selectedObjective(): IncrementalObjective? = viewsProvider.value?.objective ?: lsObjective
        val count = maxOf(configs.size, scenario.cores)
        // Clausal optimization (MaxSAT) runs core-guided search from the start as a primary complete worker
        // instead of withholding it behind incumbent discovery and an auxiliary time cap.
        val maxSat = profile.problemClass == ProblemClass.Sat && scenario.kind == Kind.COP
        val deferCore = scenario.engine == EngineMix.MIXED && scenario.btPool == null &&
            !maxSat && (count > scenario.cores || scenario.cores == 1)
        val primaryClausePeers = (0 until count).count {
            val config = configs[it % configs.size]
            config is BacktrackWorkerConfig || config is CoreGuidedWorkerConfig
        }
        val standbyClausePeers = standbyConfigs.count { it is BacktrackWorkerConfig || it is CoreGuidedWorkerConfig }
        val clausePeers = primaryClausePeers + standbyClausePeers > 1
        val hasCompletePeers = configs.any {
            it !is LocalSearchWorkerConfig || it.recipe.feasibleDescent == FeasibleDescent.RatchetAsConstraint
        }
        val weighted = weightedSource?.let { source ->
            WeightedClauseWorkers(
                source, problem, effectiveScenario, hasCompletePeers, weightedCancellation, realArithmetic,
            ) { view ->
                poolsFor(effectiveScenario, view.problem, { null }, view.objective, clausePeers, localSearchTuning)
            }
        }
        val pools = if (weighted == null) poolsFor(
            effectiveScenario,
            problem,
            ::selectedSweep,
            objective,
            clausePeers = clausePeers,
            localSearchTuning = localSearchTuning,
            scorer = scorer,
        ) else null
        val identity = weighted?.identity ?: ModelIdentity.of(problem, scorer?.objective ?: objective)
        val allConfigs = configs + standbyConfigs
        val allSeats = plan.seats + List(standbyConfigs.size) { "standby/${ArmRole.LearningProof.label}" }
        return allConfigs.mapIndexed { armId, config ->
            val standbyForLp = armId >= configs.size
            val family = config.strategy.family
            val auxiliaryProof = !standbyForLp && config is CoreGuidedWorkerConfig && deferCore
            val earlyCoreTrial = auxiliaryProof && scenario.earlyCoreAdmission
            val improvementOnly = when {
                standbyForLp -> false
                auxiliaryProof -> !scenario.earlyCoreAdmission
                config is AlnsWorkerConfig && scenario.cores == 1 &&
                    scenario.engine == EngineMix.MIXED && scenario.kind == Kind.COP -> true
                else -> armId >= plan.firstSolutionCount
            }
            val descriptor = descriptorFor(
                config, armId, family, allSeats[armId], problem, objective, scorer, weighted, pools, identity,
                effectiveScenario, auxiliaryProof, earlyCoreTrial, improvementOnly, standbyForLp,
            )
            onEvent?.let { observe ->
                val authority = when {
                    !descriptor.permitsSourceProofs -> WorkerProofAuthority.WITNESS_ONLY
                    auxiliaryProof || improvementOnly -> WorkerProofAuthority.CONDITIONED_TERMINALS
                    else -> WorkerProofAuthority.CHECKED_TERMINALS
                }
                val requirements = WorkerRequirements(WorkerFragment.FINITE,
                    if (family == ArmFamily.Backtrack) WorkerObjectiveView.CANONICAL
                    else WorkerObjectiveView.CANONICAL_WITH_GUIDANCE,
                    authority, facts.construction,
                    sourceMapping = if (weighted != null) {
                        WorkerSourceMapping.CHECKED_RECONSTRUCTION
                    } else WorkerSourceMapping.WORKING_COORDINATES)
                observe("portfolio", SearchEvent.WorkerAdmission(config.label, true,
                    requirements.toString(), emptyList(), selected = true, role = allSeats[armId]))
            }
            PortfolioArmFactory(
                binding.preparedPlan, armId, family,
                binding = { worker ->
                    SourceWorkerBinding(
                        EngineInvocation(
                            binding.preparedPlan, binding.model, binding.executionObjective,
                            executionAssumptions = worker.executionAssumptions ?: Assumptions.None,
                        ),
                        sharingInvocation = binding, provesResults = worker.permitsSourceProofs,
                    )
                },
                descriptor = descriptor,
            ) { slot ->
                val admitted = when {
                    config is CoreGuidedWorkerConfig && auxiliaryProof -> when {
                        scenario.diagnosticWorkLimit != null -> config.withWorkLimit(scenario.diagnosticWorkLimit)
                        scenario.reproducible -> config.withWorkLimit(
                            minOf(scenario.maxSliceWork, maxOf(scenario.sliceWork * 4L, 20_000L)),
                        )
                        else -> config.withActiveTimeLimit()
                    }
                    else -> config
                }
                val configured = when (admitted) {
                    is BacktrackWorkerConfig -> admitted.copy(
                        recipe = admitted.recipe.withOverrides(budget = slot.nodeBudget),
                        coreRefinement = scenario.coreRefinement,
                        backtrackTuning = backtrackTuning,
                    )
                    is CoreGuidedWorkerConfig -> admitted.copy(
                        nodeBudget = slot.nodeBudget ?: admitted.nodeBudget,
                        coreRefinement = scenario.coreRefinement,
                        backtrackTuning = backtrackTuning,
                    )
                    is LocalSearchWorkerConfig -> admitted.copy(
                        nodeBudget = slot.nodeBudget ?: admitted.nodeBudget,
                        localSearchTuning = localSearchTuning,
                    )
                    is AlnsWorkerConfig -> admitted.copy(
                        nodeBudget = slot.nodeBudget ?: admitted.nodeBudget,
                        localSearchTuning = localSearchTuning,
                        backtrackTuning = backtrackTuning,
                    )
                    else -> error("unsupported worker config: $admitted")
                }
                val worker = if (weighted != null) {
                    weighted.materialize(configured, slot.index, armId, slot.baseSeed, onEvent)
                } else {
                    val usesHints = family != ArmFamily.Backtrack
                    val site = WorkerSite(
                        problem, slot.index, armId, slot.baseSeed,
                        if (usesHints) selectedSweep() else definitionalSweep,
                        onEvent, pools, realArithmetic, relaxation,
                    )
                    if (scorer != null) configured.materializeScored(site, scorer)
                    else configured.materialize(site, objective, if (usesHints) selectedObjective() else lsObjective)
                }
                worker.bindEvidence(identity).also {
                    if (weighted != null) it.family = family
                    it.role = allSeats[armId]
                    it.earlyCoreTrial = earlyCoreTrial
                    it.retainInitialProofCoverage = auxiliaryProof
                    it.improvementOnly = improvementOnly
                    it.standbyForLp = standbyForLp
                }
                worker
            }
        }
    }

    @InternalKlauseApi
    fun runtimeBinding(problem: BakedProblem, objective: Objective?): EngineInvocation = EngineInvocation(
        SourcePlanView(
            Any(), problem, problem, objective as? LinearObjective,
            sourceBoolCount = problem.numBoolVars,
            sourceIntCount = problem.numIntVars,
            sourceRealCount = problem.numRealVars,
        ),
        ModelIdentity.of(problem, objective),
        objective,
    )

    @InternalKlauseApi
    fun bindRuntime(worker: PortfolioWorker, binding: EngineInvocation): PortfolioWorker = worker.bindSource(
        SourceWorkerBinding(
            EngineInvocation(
                binding.preparedPlan,
                binding.model,
                binding.executionObjective,
                executionAssumptions = worker.executionAssumptions ?: Assumptions.None,
            ),
            sharingInvocation = binding,
            provesResults = worker.permitsSourceProofs,
        ),
    )

    // The lock is a no-op on one lane, where the clause pool is only cross-segment memory.
    private fun poolsFor(
        scenario: PortfolioScenario,
        problem: BakedProblem,
        definitionalSweep: () -> DefinitionalSweep?,
        objective: LinearObjective?,
        clausePeers: Boolean,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        scorer: ObjectiveScorer? = null,
    ): SharedPools? {
        if (scenario.engine == EngineMix.LOCAL_SEARCH) return null
        val identity = ModelIdentity.of(problem, scorer?.objective ?: objective)
        val concurrent = scenario.cores != 1
        // A caller's score has no row to bound or cut, and what its searches learn rests on their own incumbents.
        val linear = scorer == null
        val cuts = if (linear && scenario.shareCuts) scenario.relaxation.createCutStore(concurrent) else null
        val nativeProjection = PropagationProblem.forNativeWorkers(problem)
        val builtInPropagation = problem.factorProjections?.nativePropagation != false
        val propagationIndexes = if (nativeProjection == null && builtInPropagation) {
            SharedPropagationIndexes(problem, Mutex(concurrent))
        } else null
        // The bound managers are present for every linear objective and on a CSP, where no arm publishes to them.
        return SharedPools(
            if (linear && clausePeers) {
                SharedClausePool(
                    Mutex(concurrent),
                    booleanOnly = problem.numIntVars == 0,
                )
            } else {
                null
            },
            cuts,
            if (linear) SharedObjectiveBound(Mutex(concurrent), identity) else null,
            if (linear) SharedVarBounds(problem.numIntVars, Mutex(concurrent), identity.forObjective(null)) else null,
            IncumbentExchange.minimizing(),
            ContributionTally(Mutex(concurrent)),
            nativeProjection = nativeProjection,
            identity = identity,
            propagationIndexes = propagationIndexes,
            rootLpPoint = if (linear) SharedRootLpPoint() else null,
            buildLocalSearchProjection = {
                LocalSearchPreparation(
                    problem,
                    LocalSearchModel.of(problem, localSearchTuning.scheduleWindow).domains,
                    Mutex(concurrent),
                ).takeIf { it.shareable }
            },
            buildLocalSearchInvariants = {
                InvariantNetworkPreparation(
                    definitionalSweep(),
                    problem.numIntVars,
                    problem.numBoolVars,
                    Mutex(concurrent),
                )
            },
        )
    }

    @Suppress("LongParameterList")
    private fun descriptorFor(
        config: WorkerConfig,
        armId: Int,
        family: ArmFamily,
        role: String?,
        problem: BakedProblem,
        objective: LinearObjective?,
        scorer: ObjectiveScorer?,
        weighted: WeightedClauseWorkers?,
        pools: SharedPools?,
        identity: ModelIdentity,
        scenario: PortfolioScenario,
        auxiliaryProof: Boolean,
        earlyCoreTrial: Boolean,
        improvementOnly: Boolean,
        standbyForLp: Boolean,
    ): PortfolioWorkerDescriptor {
        val label = (config as? AlnsWorkerConfig)?.profile?.label ?: config.label
        val sampleParams = (config as? BacktrackWorkerConfig)?.recipe?.build(scenario.seed + 1000L + armId, null)
        val permitsSourceProofs = when (config) {
            is CoreGuidedWorkerConfig -> weighted != null ||
                (objective != null && CoreGuidedSearch.scalarProofs(problem, objective))
            is BacktrackWorkerConfig -> config.arm != BacktrackArm.CoreGuided ||
                weighted != null || (objective != null && CoreGuidedSearch.scalarProofs(problem, objective))
            is LocalSearchWorkerConfig -> weighted == null ||
                config.recipe.feasibleDescent == FeasibleDescent.RatchetAsConstraint
            is AlnsWorkerConfig -> weighted == null
            else -> error("unsupported worker config: $config")
        }
        val restartingSearch = sampleParams != null && (sampleParams.emaRestart ||
            sampleParams.adaptiveRestart || sampleParams.lubyRestartBase != null)
        return PortfolioWorkerDescriptor(
            label = "${config.strategy.labelPrefix}/$label",
            armId = armId,
            family = family,
            withInstructions = family != ArmFamily.Backtrack,
            backtrackArm = (config as? BacktrackWorkerConfig)?.arm,
            role = role,
            auxiliaryProof = auxiliaryProof,
            earlyCoreTrial = earlyCoreTrial,
            retainInitialProofCoverage = auxiliaryProof,
            improvementOnly = improvementOnly,
            standbyForLp = standbyForLp,
            deferParallelMaterialization = weighted == null || standbyForLp,
            restartingSearch = restartingSearch,
            controlsObjectiveCutoff = config is BacktrackWorkerConfig && objective != null,
            permitsSourceProofs = permitsSourceProofs,
            sharing = if (family != ArmFamily.Backtrack) emptySet() else sharingOf(
                pools?.takeIf { it.identity?.matches(identity) != false },
                objective,
                sampleParams.takeIf { (config as? BacktrackWorkerConfig)?.arm != BacktrackArm.CoreGuided },
                scenario.relaxation,
            ),
            sharedPools = pools,
            optimalityGap = scenario.optimalityGap?.takeIf { objective != null && pools?.identity != null },
            scorer = scorer,
            evidenceModel = identity,
            executionAssumptions = sampleParams?.assumptions ?: Assumptions.None,
        )
    }
}

private val WorkerConfig.strategy: ExecutionStrategy
    get() = when (this) {
        is BacktrackWorkerConfig, is CoreGuidedWorkerConfig -> ExecutionStrategy.COMPLETE
        is LocalSearchWorkerConfig -> ExecutionStrategy.LOCAL_SEARCH
        is AlnsWorkerConfig -> ExecutionStrategy.ALNS
        else -> error("unsupported worker config: $this")
    }
