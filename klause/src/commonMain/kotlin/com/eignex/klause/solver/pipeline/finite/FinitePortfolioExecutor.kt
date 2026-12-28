package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.portfolio.BacktrackArm
import com.eignex.klause.portfolio.CompanionRole
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LINEAR_MIP_LP_SHARE
import com.eignex.klause.portfolio.MAXSAT_CORE_SHARE
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioBuilder
import com.eignex.klause.portfolio.PortfolioDiagnostics
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioExecutor
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioInvocationPolicy
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PreparedSourceHints
import com.eignex.klause.portfolio.ProblemFacts
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.binaryIntegers
import com.eignex.klause.portfolio.continuousMajority
import com.eignex.klause.portfolio.isLinearBnbModel
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.portfolio.scoreVerifier
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.neighborhood.JointRepairObservation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.validation.finiteWitnessVerifier
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl

/** Materializes [scenario] over [problem] and schedules it on one lane per core, checking every result an arm
 *  claims against [problem] and reporting each arm quarantined for a refuted claim to [onFault]. */
internal fun FinitePipeline.portfolioExecutor(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
    onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
    onFault: ((ArmFault) -> Unit)? = null,
): PortfolioExecutor = portfolioExecutor(
    problem, scenario, objective, onEvent, onFault,
    problem.prepareExecutionPlan(objective = objective, preferFinite = true), ExecutionControl.Never,
)

internal fun FinitePipeline.portfolioExecutor(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
    onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
    onFault: ((ArmFault) -> Unit)?,
    preparedPlan: PreparedSourcePlan,
    cancellation: ExecutionControl,
    sourceHints: ((Set<ExecutionStrategy>) -> PreparedSourceHints?)? = null,
    numericalCompanions: FiniteNumericalOptions? = null,
    booleanProofTasks: Boolean? = false,
    onLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
    onGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
    onJointRepair: ((String, Long, JointRepairObservation) -> Unit)? = null,
    onSession: ((String, PropagationSession) -> Unit)? = null,
    onRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
    weightedSource: WeightedClauseSource? = null,
    scorer: ObjectiveScorer? = null,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): PortfolioInvocation {
    require(scenario.diagnosticWorkLimit == null || problem.numRealVars == 0) {
        "portfolio-work requires a finite Boolean/integer source without numerical companions"
    }
    val profile = finiteProblemProfile(problem, scenario.kind == Kind.COP, weightedSource)
    val minimized = scorer?.objective ?: objective
    val identity = ModelIdentity.of(weightedSource ?: problem, minimized)
    val binding = EngineInvocation(preparedPlan, identity, minimized)
    val weightedIncumbents = weightedSource?.let { source ->
        val cost = WeightedClauseObjective(source)
        PortfolioIncumbents.exact { sample -> cost.evaluateExact(sample, cancellation) }
    }
    val companionArms = FiniteCompanionArms.assemble(problem, scenario, objective,
        FiniteCompanionControls(params = numericalCompanions?.params,
            onJointRepair = onJointRepair,
            numericalRepairCheck = numericalCompanions?.numericalRepairCheck,
            bnbTuning = bnbTuning,
            lpTuning = lpTuning),
        cancellation, onEvent)
    val finiteFactories = PortfolioBuilder.factories(
        problem, scenario, objective, null, null, onEvent,
        profile, sourceHints, onLpQuery,
        acceptedIncumbents = companionArms.guidanceIncumbents?.let { canonical ->
            IncumbentSource { canonical.projected()?.takeIf { it.objective.isFinite() } }
        },
        onGuidance = onGuidance, onSession = onSession, onRootPoint = onRootPoint,
        weightedSource = weightedSource,
        weightedCancellation = cancellation,
        scorer = scorer,
        bnbTuning = bnbTuning,
        localSearchTuning = localSearchTuning,
        backtrackTuning = backtrackTuning,
        lpTuning = lpTuning,
    ).map { factory ->
        PortfolioArmFactory(preparedPlan, factory.armId, factory.family, binding = { worker ->
            SourceWorkerBinding(
                EngineInvocation(
                    preparedPlan,
                    identity,
                    minimized,
                    executionAssumptions = worker.executionAssumptions ?: Assumptions.None,
                ),
                sharingInvocation = binding,
                provesResults = worker.permitsSourceProofs,
            )
        }, descriptor = factory.descriptor) { slot ->
            // The leading numerical probe does not renumber the finite workers' seed positions.
            factory.materialize(slot.index - companionArms.finiteSeedOffset, slot.baseSeed, slot.nodeBudget)
        }
    }
    val roster = companionArms.arrange(preparedPlan, finiteFactories)
    // A continuous LP has one root and no branch for another copy of the same recipe to steal.
    val rootOnly = scenario.cores > 1 && profile.problemClass == ProblemClass.Continuous &&
        (scenario.btPool?.size ?: 1) == 1 && isLinearBnbModel(problem) &&
        !problem.statesRealChoices() && roster.singleLpRecipe()
    val factories = if (rootOnly) roster.take(1) else roster
    return PortfolioInvocation(
        preparedPlan,
        factories,
        PortfolioInvocationControls(
            parallelism = if (rootOnly) 1 else scenario.cores, workerSeed = scenario.seed, cancellation = cancellation,
            nodeBudget = scenario.nodeBudget,
            baseSliceWork = scenario.sliceWork, maxSliceWork = scenario.maxSliceWork,
            sliceGrowth = scenario.sliceGrowth, phaseRetention = scenario.phaseRetention,
            reseedStaleThreshold = scenario.reseedStaleThreshold,
            booleanProofTasks = booleanProofTasks,
            reproducible = scenario.reproducible,
            onProgress = if (scenario.reportPortfolioProgress) { event ->
                onEvent?.invoke("portfolio", SearchEvent.PortfolioDiagnostic(event))
            } else null,
            diagnostics = scenario.diagnosticWorkLimit?.let { limit ->
                PortfolioDiagnostics(limit, scenario.seed) { event ->
                    onEvent?.invoke("portfolio", SearchEvent.PortfolioDiagnostic(event))
                }
            },
        ),
        PortfolioEvidence(identity, when {
            weightedSource != null -> finiteWitnessVerifier(problem, null, cancellation)
            scorer != null -> scoreVerifier(scorer)
            else -> CandidateVerifier.trusting()
        }).bindInvocation(binding, cancellation),
        objective,
        onFault,
        optimizationIncumbents = weightedIncumbents ?: companionArms.incumbents,
        preparationStages = companionArms.preparationStages,
        objectiveBound = companionArms.objectiveBound,
    ) { workers ->
        val arms = workers.map { it.backtrackArm }
        val facts = finiteProblemFacts(
            problem, profile, scenario.lpCeiling, objective, weightedSource, scorer, lpTuning,
        )
        val wholeRun = clausalProofShares(scenario, profile, arms).orElse {
            maxSatCoreShares(scenario, profile, workers).orElse {
                linearMipLpShares(
                    scenario,
                    profile,
                    facts,
                    arms,
                    problem.continuousMajority,
                    problem.binaryIntegers,
                    hasNumericalCompanion = workers.any { it.companionRole == CompanionRole.NumericalTraversal },
                )
            }
        }
        val finitePre = if (wholeRun.isEmpty()) {
            continuousLpShares(
                scenario,
                profile,
                arms,
                objective,
                problem.continuousMajority,
                problem.binaryIntegers,
            ).orElse { booleanIncumbentShares(workers) }
        } else {
            DoubleArray(0)
        }
        val reservedPre = companionArms.reserve(workers, finitePre)
        val probes = if (scenario.engine == EngineMix.MIXED && scenario.kind == Kind.COP &&
            scenario.btPool == null && scenario.lsPool == null && profile.realColumns &&
            !facts.mixedIntegerLinear && !scenario.explicitArms
        ) {
            workers.indices.filter { arm -> arms[arm] == BacktrackArm.LpDefault }.toSet()
        } else {
            emptySet()
        }
        val probeWeights = companionArms.probeWeights(workers) ?: intArrayOf()
        PortfolioInvocationPolicy(
            profile,
            shares = wholeRun,
            preIncumbentShares = reservedPre,
            reserveBeforeIncumbentOnly = false,
            probes = probes,
            probeWeights = probeWeights,
        )
    }
}

private fun List<PortfolioArmFactory>.singleLpRecipe(): Boolean {
    val arm = firstOrNull()?.descriptor?.backtrackArm
    if (arm != BacktrackArm.LpDefault && arm != BacktrackArm.LpAggressive) return false
    return all { factory ->
        val descriptor = factory.descriptor ?: return@all false
        descriptor.backtrackArm == arm && descriptor.executionAssumptions.isEmpty &&
            descriptor.executionAssumptions.deductions.isEmpty && !descriptor.improvementOnly
    }
}

internal fun finiteProblemProfile(
    problem: BakedProblem,
    optimizing: Boolean,
    weighted: WeightedClauseSource?,
): ProblemProfile {
    val profile = problemProfileOf(problem, optimizing)
    // A soft-only WCNF has clausal structure even though its hard model is empty.
    val softOnly = problem.numFactors == 0 && (weighted?.numSoftClauses ?: 0) > 0
    return if (softOnly) profile.copy(problemClass = ProblemClass.Sat) else profile
}

internal fun finiteProblemFacts(
    problem: BakedProblem,
    profile: ProblemProfile,
    lpCeiling: LpConfig,
    objective: LinearObjective?,
    weighted: WeightedClauseSource?,
    scorer: ObjectiveScorer?,
    lpTuning: LpTuning,
): ProblemFacts = when {
    scorer != null -> ProblemFacts.ofScored(problem, profile, lpCeiling, lpTuning = lpTuning)
    weighted == null -> ProblemFacts.of(problem, profile, lpCeiling, objective, lpTuning = lpTuning)
    else -> ProblemFacts.ofWeightedClauses(
        problem, profile, lpCeiling, weighted.numSoftClauses > 0, null, lpTuning = lpTuning,
    )
}

internal val PortfolioScenario.customArms: Boolean
    get() = btPool != null || lsPool != null || btEdit != null || annotationArm != null

private fun soloShare(size: Int, arm: Int, share: Double): DoubleArray =
    if (arm < 0) DoubleArray(0) else DoubleArray(size).also { it[arm] = share }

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
    arms: List<BacktrackArm?>,
): DoubleArray {
    if (scenario.kind != Kind.CSP || scenario.engine != EngineMix.MIXED ||
        profile.problemClass != ProblemClass.Sat || scenario.customArms
    ) {
        return DoubleArray(0)
    }
    // A refutation supplies no incumbent progress, so family rewards cannot identify its approaching proof.
    return soloShare(arms.size, arms.indexOf(BacktrackArm.ClausalBalanced), 0.98)
}

internal fun continuousLpShares(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    arms: List<BacktrackArm?>,
    objective: LinearObjective?,
    continuousMajority: Boolean = false,
    binaryIntegers: Boolean = false,
): DoubleArray {
    if (continuousMajority && !binaryIntegers) return DoubleArray(0)
    if (objective?.realCoefficientValues?.any { it != 0.0 } != true) return DoubleArray(0)
    if (!LpConfig.AUTO.cappedUnder(scenario.lpCeiling).resolved(LpTechnique.BOUNDING)) return DoubleArray(0)
    if (scenario.kind != Kind.COP || scenario.engine != EngineMix.MIXED ||
        !profile.realColumns || scenario.btPool != null || scenario.lsPool != null
    ) {
        return DoubleArray(0)
    }
    // LP is the complete arm that optimizes continuous objective columns. Its expensive first solves can
    // outweigh several cheap slices before it reaches a witness, so reserve time for that descent.
    return soloShare(arms.size, arms.indexOf(BacktrackArm.LpDefault), 0.5)
}

internal fun maxSatCoreShares(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    workers: List<PortfolioWorker>,
): DoubleArray {
    if (scenario.cores != 1 || scenario.kind != Kind.COP || scenario.engine != EngineMix.MIXED ||
        profile.problemClass != ProblemClass.Sat || scenario.customArms
    ) {
        return DoubleArray(0)
    }
    val core = workers.indexOfFirst {
        it.label == "bt/core-guided" && !it.auxiliaryProof && !it.improvementOnly
    }
    return soloShare(workers.size, core, MAXSAT_CORE_SHARE)
}

@Suppress("LongParameterList")
internal fun linearMipLpShares(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    facts: ProblemFacts,
    arms: List<BacktrackArm?>,
    continuousMajority: Boolean = false,
    binaryIntegers: Boolean = false,
    hasNumericalCompanion: Boolean = false,
): DoubleArray {
    if (hasNumericalCompanion || scenario.kind != Kind.COP || scenario.engine != EngineMix.MIXED ||
        profile.problemClass == ProblemClass.Sat || scenario.btPool != null || scenario.lsPool != null
    ) {
        return DoubleArray(0)
    }
    if (!facts.integerLinear && !facts.mixedIntegerLinear && !facts.pseudoBooleanLinear) return DoubleArray(0)
    if (facts.mixedIntegerLinear && continuousMajority && !binaryIntegers) return DoubleArray(0)
    if (!LpConfig.AUTO.cappedUnder(scenario.lpCeiling).resolved(LpTechnique.BOUNDING)) return DoubleArray(0)
    return soloShare(arms.size, arms.indexOf(BacktrackArm.LpDefault), LINEAR_MIP_LP_SHARE)
}

private inline fun DoubleArray.orElse(fallback: () -> DoubleArray): DoubleArray =
    if (isNotEmpty()) this else fallback()
