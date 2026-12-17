package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioBuilder
import com.eignex.klause.portfolio.PortfolioDiagnostics
import com.eignex.klause.portfolio.PortfolioEvent
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioExecutor
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.binaryIntegers
import com.eignex.klause.portfolio.continuousMajority
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.ProblemClass
import com.eignex.klause.solver.ProblemProfile
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.validation.finiteWitnessVerifier
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Materializes [scenario] over [problem] and schedules it on one lane per core, checking every result an arm
 *  claims against [problem] and reporting each arm quarantined for a refuted claim to [onFault]. */
fun FinitePipeline.portfolioExecutor(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
    lsObjective: IncrementalObjective?,
    definitionalSweep: DefinitionalSweep?,
    onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
    onFault: ((ArmFault) -> Unit)? = null,
): PortfolioExecutor = portfolioExecutor(
    problem, scenario, objective, lsObjective, definitionalSweep, onEvent, onFault,
    problem.prepareExecutionPlan(objective = objective, preferFinite = true), ExecutionControl.Never,
)

internal fun FinitePipeline.portfolioExecutor(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
    lsObjective: IncrementalObjective?,
    definitionalSweep: DefinitionalSweep?,
    onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
    onFault: ((ArmFault) -> Unit)?,
    preparedPlan: PreparedSourcePlan,
    cancellation: ExecutionControl,
): PortfolioExecutor = portfolioExecutor(
    problem, scenario, objective, lsObjective, definitionalSweep,
    onEvent, onFault, preparedPlan, cancellation, false,
)

internal class FiniteIncumbentReuseControls(
    val capacityBranchGuidance: Boolean = false,
    val jointCapacityPoses: Boolean = false,
    val jointMixedResidual: Boolean = false,
    val automatic: Boolean = false,
)

internal fun FinitePipeline.portfolioExecutor(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
    lsObjective: IncrementalObjective?,
    definitionalSweep: DefinitionalSweep?,
    onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
    onFault: ((ArmFault) -> Unit)?,
    preparedPlan: PreparedSourcePlan,
    cancellation: ExecutionControl,
    numericalCompletion: Boolean,
    sourceHints: ((Set<ExecutionStrategy>) -> PreparedSourceHints?)? = null,
    numericalCompanions: FiniteNumericalOptions? = null,
    objectiveCoordinates: ObjectiveCoordinateView? = null,
    incumbentCompletionCheck: ((Sample, BigFraction, ExecutionControl) -> Boolean)? = null,
    improvementProofShare: Double = 0.5,
    deferLpProbes: Boolean = false,
    bufferedPublications: Boolean = false,
    includeRestartingProof: Boolean = false,
    probePolicy: InitialProbePolicy = InitialProbePolicy.ORDINARY,
    booleanProofTasks: Boolean? = false,
    fundedCompanions: Boolean = false,
    waitForCompanionImprovement: Boolean = false,
    privateRebuildBudgetOnly: Boolean = false,
    adaptiveCompanionRepair: Boolean = false,
    incumbentReuse: FiniteIncumbentReuseControls = FiniteIncumbentReuseControls(),
    onLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
    onGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
    onJointRepair: ((String, Long, JointRepairObservation) -> Unit)? = null,
    onSession: ((String, PropagationSession) -> Unit)? = null,
    onRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
    automaticIntegerRows: Boolean = false,
    weightedSource: WeightedClauseSource? = null,
): PortfolioInvocation {
    require(scenario.diagnosticWorkLimit == null || problem.numRealVars == 0) {
        "portfolio-work requires a finite Boolean/integer source without numerical companions"
    }
    val hardProfile = ProblemProfile.of(problem, scenario.kind == Kind.COP)
    // A soft-only WCNF has clausal structure even though its hard model is empty.
    val profile = if (problem.numFactors == 0 && (weightedSource?.numSoftClauses ?: 0) > 0) {
        hardProfile.copy(problemClass = ProblemClass.Sat)
    } else hardProfile
    val curatedPortfolio = scenario.cores == 1 && scenario.kind == Kind.COP && scenario.engine == EngineMix.MIXED &&
        !scenario.explicitArms && scenario.arms == PortfolioScenario.DEFAULT_ARMS &&
        scenario.btPool == null && scenario.lsPool == null && scenario.btEdit == null
    val curatedFiniteInteger = curatedPortfolio && profile.problemClass == ProblemClass.FiniteCp &&
        problem.numBoolVars == 0 && scenario.annotationArm == null
    val supportedProbeSource = if (probePolicy == InitialProbePolicy.HEURISTIC_SECOND) {
        curatedPortfolio && profile.problemClass in setOf(ProblemClass.Sat, ProblemClass.PseudoBoolean,
            ProblemClass.FiniteCp)
    } else curatedFiniteInteger
    if (deferLpProbes && !curatedFiniteInteger) {
        pipelineConfigError("portfolio-lp-start requires a curated single-core mixed finite integer optimization")
    }
    if (bufferedPublications && (!curatedFiniteInteger || scenario.diagnosticWorkLimit != null ||
            cancellation.deadline() == null || problem.numRealVars != 0)) {
        pipelineConfigError(
            "portfolio-publications requires curated elapsed single-core mixed finite integer optimization",
        )
    }
    if (probePolicy != InitialProbePolicy.ORDINARY && (!supportedProbeSource || scenario.diagnosticWorkLimit != null ||
            cancellation.deadline() == null)) {
        pipelineConfigError("portfolio-probes requires curated elapsed single-core mixed finite optimization " +
            "within the selected policy's source scope")
    }
    val identity = ModelIdentity.of(weightedSource ?: problem, objective)
    val binding = EngineInvocation(preparedPlan, identity, objective)
    val weightedIncumbents = weightedSource?.let { source ->
        val cost = WeightedClauseObjective(source)
        PortfolioIncumbents.exact { sample -> cost.evaluateExact(sample, cancellation) }
    }
    val companionArms = FiniteCompanionArms.assemble(problem, scenario, objective,
        FiniteCompanionControls(params = numericalCompanions?.params,
            incumbentCompletionCheck = incumbentCompletionCheck,
            funded = fundedCompanions, waitForImprovement = waitForCompanionImprovement,
            adaptiveRepair = adaptiveCompanionRepair, onJointRepair = onJointRepair,
            frontierProofLearning = numericalCompanions?.frontierProofLearning ?: SourceProofLearning.Automatic,
            frontierBranching = numericalCompanions?.frontierBranching ?: SourceReliabilityBranching.Automatic,
            numericalRepairCheck = numericalCompanions?.numericalRepairCheck,
            incumbentReuse = incumbentReuse),
        cancellation, onEvent)
    val finiteFactories = PortfolioBuilder.factories(
        problem, scenario, objective, lsObjective, definitionalSweep, onEvent,
        profile, numericalCompletion, sourceHints, objectiveCoordinates, bufferedPublications, onLpQuery,
        acceptedIncumbents = companionArms.guidanceIncumbents?.let { canonical ->
            IncumbentSource { canonical.projected()?.takeIf { it.objective.isFinite() } }
        },
        onGuidance = onGuidance, onSession = onSession, onRootPoint = onRootPoint,
        automaticIntegerRows = automaticIntegerRows,
        weightedSource = weightedSource,
        weightedCancellation = cancellation,
    ).map { factory ->
        PortfolioArmFactory(preparedPlan, factory.armId, factory.family, binding = { worker ->
            SourceWorkerBinding(
                EngineInvocation(
                    preparedPlan,
                    identity,
                    objective,
                    executionAssumptions = worker.executionAssumptions ?: Assumptions.None,
                ),
                sharingInvocation = binding,
                provesResults = worker.permitsSourceProofs,
            )
        }) { slot ->
            // The leading numerical probe does not renumber the finite workers' seed positions.
            factory.materialize(slot.index - companionArms.finiteSeedOffset, slot.baseSeed, slot.nodeBudget)
        }
    }
    val factories = companionArms.arrange(preparedPlan, finiteFactories)
    return PortfolioInvocation(
        preparedPlan,
        factories,
        PortfolioInvocationControls(
            parallelism = scenario.cores, workerSeed = scenario.seed, cancellation = cancellation,
            nodeBudget = scenario.nodeBudget,
            baseSliceWork = scenario.sliceWork, maxSliceWork = scenario.maxSliceWork,
            sliceGrowth = scenario.sliceGrowth, phaseRetention = scenario.phaseRetention,
            reseedStaleThreshold = scenario.reseedStaleThreshold,
            rewardPolicy = scenario.rewardPolicy,
            improvementProofShare = improvementProofShare,
            includeRestartingProof = includeRestartingProof,
            booleanProofTasks = booleanProofTasks,
            onProgress = if (scenario.reportPortfolioProgress) { event ->
                onEvent?.invoke("portfolio", SearchEvent.PortfolioDiagnostic(event))
            } else null,
            diagnostics = scenario.diagnosticWorkLimit?.let { limit ->
                PortfolioDiagnostics(limit, scenario.seed) { event ->
                    onEvent?.invoke("portfolio", SearchEvent.PortfolioDiagnostic(event))
                }
            },
        ),
        PortfolioEvidence(identity, if (weightedSource == null) CandidateVerifier.trusting() else
            finiteWitnessVerifier(problem, null, Assumptions.None, cancellation))
            .bindInvocation(binding, cancellation),
        objective,
        onFault,
        optimizationIncumbents = weightedIncumbents ?: companionArms.incumbents,
        preparationStages = companionArms.preparationStages,
        livePreparationStages = companionArms.livePreparationStages,
        objectiveBound = companionArms.objectiveBound,
    ) { workers ->
        companionArms.bindWorkers(workers)
        val proofShares = clausalProofShares(scenario, profile, workers.map { it.label }, privateRebuildBudgetOnly)
        val shares = if (proofShares.isEmpty()) {
            continuousLpShares(
                scenario,
                profile,
                workers.map { it.label },
                objective,
                problem.continuousMajority,
                problem.binaryIntegers,
            )
        } else {
            proofShares
        }
        val finiteReserved = if (shares.isEmpty()) booleanIncumbentShares(workers) else shares
        val reserved = companionArms.reserve(workers, finiteReserved)
        val probes = if (scenario.cores == 1 && scenario.engine == EngineMix.MIXED && scenario.kind == Kind.COP &&
            scenario.btPool == null && scenario.lsPool == null && profile.realColumns && !scenario.explicitArms
        ) {
            workers.indices.filter { arm -> workers[arm].label == "bt/lp-default" }.toSet()
        } else {
            emptySet()
        }
        val deferred = if (deferLpProbes) deferredLpProbes(workers) else null
        val probeWeights = when {
            probePolicy == InitialProbePolicy.LEADER_HALF -> leadingProbeWeights(workers)
            probePolicy == InitialProbePolicy.LP_TRANSFER -> lpTransferredProbeWeights(workers)
            else -> companionArms.probeWeights(workers) ?: intArrayOf()
        }
        PortfolioInvocationPolicy(profile, reserved, reserveBeforeIncumbentOnly = true, probes = probes,
            probeWeights = probeWeights,
            probeRanks = if (probePolicy == InitialProbePolicy.HEURISTIC_SECOND)
                heuristicSecondProbeRanks(workers) else intArrayOf(),
            initialHeuristics = when (probePolicy) {
                InitialProbePolicy.FAMILY_WORK, InitialProbePolicy.ALNS_WORK -> workers.indices.filter { arm ->
                    arm < scenario.arms && workers[arm].family == ArmFamily.LocalSearch &&
                        !workers[arm].startAfterIncumbent && !workers[arm].improvementOnly &&
                        !workers[arm].auxiliaryProof
                }.toSet()
                InitialProbePolicy.HEURISTIC_WORK -> workers.indices.filter { arm ->
                    workers[arm].family in setOf(ArmFamily.LocalSearch, ArmFamily.Lns) && !workers[arm].auxiliaryProof
                }.toSet()
                else -> emptySet()
            },
            heuristicTargets = if (probePolicy == InitialProbePolicy.ALNS_WORK) workers.indices.filter { arm ->
                workers[arm].family == ArmFamily.Lns && !workers[arm].auxiliaryProof
            }.toSet() else null,
            onProgress = deferred)
    }
}

internal fun heuristicSecondProbeRanks(workers: List<PortfolioWorker>): IntArray {
    val initial = workers.indices.filter {
        !workers[it].startAfterIncumbent && !workers[it].improvementOnly && !workers[it].auxiliaryProof
    }
    val leader = initial.firstOrNull() ?: return intArrayOf()
    if (workers[leader].family != ArmFamily.Backtrack || !workers[leader].permitsSourceProofs) return intArrayOf()
    val heuristic = initial.firstOrNull { workers[it].family == ArmFamily.LocalSearch } ?: return intArrayOf()
    val order = listOf(leader, heuristic) + workers.indices.filter { it != leader && it != heuristic }
    return IntArray(workers.size).also { ranks ->
        order.forEachIndexed { rank, arm -> ranks[arm] = rank }
    }
}

internal fun leadingProbeWeights(workers: List<PortfolioWorker>): IntArray {
    val initial = workers.indices.filter {
        !workers[it].startAfterIncumbent && !workers[it].improvementOnly && !workers[it].auxiliaryProof
    }
    val leader = initial.firstOrNull {
        workers[it].family == ArmFamily.Backtrack && workers[it].permitsSourceProofs
    } ?: return intArrayOf()
    return IntArray(workers.size) { if (it == leader) (initial.size - 1).coerceAtLeast(1) else 1 }
}

internal fun lpTransferredProbeWeights(workers: List<PortfolioWorker>): IntArray {
    val initial = workers.indices.filter {
        !workers[it].startAfterIncumbent && !workers[it].improvementOnly && !workers[it].auxiliaryProof
    }
    val leader = initial.firstOrNull {
        workers[it].family == ArmFamily.Backtrack && workers[it].permitsSourceProofs && !workers[it].isLpProbe()
    } ?: return intArrayOf()
    val donors = initial.filter { workers[it].isLpProbe() }
    if (donors.isEmpty()) return intArrayOf()
    return IntArray(workers.size) { arm ->
        when (arm) {
            leader -> 2 + donors.size
            in donors -> 1
            else -> 2
        }
    }
}

private fun PortfolioWorker.isLpProbe(): Boolean = when (label) {
    "bt/lp-default", "bt/lp-aggressive", "bt/lp-conservative" -> true
    else -> false
}

internal fun deferredLpProbes(workers: List<PortfolioWorker>): ((PortfolioEvent) -> Unit)? {
    val delayed = workers.indices.filter {
        workers[it].isLpProbe() && !workers[it].startAfterIncumbent
    }
    val pending = workers.indices.filter {
        it !in delayed && !workers[it].startAfterIncumbent &&
            !workers[it].improvementOnly && !workers[it].auxiliaryProof
    }.toMutableSet()
    if (delayed.isEmpty() || pending.isEmpty()) return null
    delayed.forEach { workers[it].startAfterIncumbent = true }
    var released = false
    return observer@{ event ->
        if (released) return@observer
        val progress = (event as? PortfolioEvent.Progressed)?.progress ?: return@observer
        if (progress.idleCredit) return@observer
        pending.remove(progress.arm)
        if (progress.acceptedIncumbent || pending.isEmpty()) {
            delayed.forEach { workers[it].startAfterIncumbent = false }
            released = true
        }
    }
}

internal fun booleanIncumbentShares(workers: List<PortfolioWorker>): DoubleArray {
    if (workers.none { it.auxiliaryProof }) return DoubleArray(0)
    val complete = workers.indices.filter {
        workers[it].family == ArmFamily.Backtrack && !workers[it].auxiliaryProof && !workers[it].improvementOnly
    }
    if (complete.isEmpty()) return DoubleArray(0)
    val families = workers.map { it.family }.distinct().size
    val share = 1.0 / families / complete.size
    return DoubleArray(workers.size).also { shares -> complete.forEach { shares[it] = share } }
}

internal fun clausalProofShares(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    labels: List<String>,
    privateRebuildBudgetOnly: Boolean = false,
): DoubleArray {
    if (scenario.cores != 1 || scenario.kind != Kind.CSP || scenario.engine != EngineMix.MIXED ||
        profile.problemClass != ProblemClass.Sat || scenario.btPool != null || scenario.lsPool != null ||
        (scenario.btEdit != null && !privateRebuildBudgetOnly) || scenario.annotationArm != null
    ) {
        return DoubleArray(0)
    }
    val proof = labels.indexOf("bt/clausal-balanced")
    if (proof < 0) return DoubleArray(0)
    // A refutation supplies no incumbent progress, so family rewards cannot identify its approaching proof.
    return DoubleArray(labels.size).also { it[proof] = 0.98 }
}

internal fun continuousLpShares(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    labels: List<String>,
    objective: LinearObjective?,
    continuousMajority: Boolean = false,
    binaryIntegers: Boolean = false,
): DoubleArray {
    if (continuousMajority && !binaryIntegers) return DoubleArray(0)
    if (objective?.realCoefficientValues?.any { it != 0.0 } != true) return DoubleArray(0)
    if (!LpConfig.AUTO.cappedUnder(scenario.lpCeiling).resolved(LpTechnique.BOUNDING)) return DoubleArray(0)
    if (scenario.cores != 1 || scenario.kind != Kind.COP || scenario.engine != EngineMix.MIXED ||
        !profile.realColumns || scenario.btPool != null || scenario.lsPool != null
    ) {
        return DoubleArray(0)
    }
    val lp = labels.indexOf("bt/lp-default")
    if (lp < 0) return DoubleArray(0)
    // LP is the complete arm that optimizes continuous objective columns. Its expensive first solves can
    // outweigh several cheap slices before it reaches a witness, so reserve time for that descent.
    return DoubleArray(labels.size).also { it[lp] = 0.5 }
}
