package com.eignex.klause.solver.pipeline.finite
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.portfolio.BacktrackArm
import com.eignex.klause.portfolio.DEFAULT_MAX_SLICE_WORK
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LINEAR_MIP_LP_SHARE
import com.eignex.klause.portfolio.MAXSAT_CORE_SHARE
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioBuilder
import com.eignex.klause.portfolio.PortfolioDiagnostics
import com.eignex.klause.portfolio.PortfolioExecutor
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioInvocationPolicy
import com.eignex.klause.portfolio.PortfolioRelaxationSupport
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PreparedSourceHints
import com.eignex.klause.portfolio.ProblemFacts
import com.eignex.klause.portfolio.automaticLocalSearch
import com.eignex.klause.portfolio.binaryIntegers
import com.eignex.klause.portfolio.continuousMajority
import com.eignex.klause.portfolio.isLinearBnbModel
import com.eignex.klause.portfolio.of
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.portfolio.routePortfolio
import com.eignex.klause.portfolio.scoreVerifier
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.portfolio.LpPortfolioSupport
import com.eignex.klause.solver.portfolio.withLp
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.validation.finite.finiteWitnessVerifier
import com.eignex.klause.source.ExecutionStrategy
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
    numericalRepair: NumericalRepairOptions? = null,
    weightedSource: WeightedClauseSource? = null,
    scorer: ObjectiveScorer? = null,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    sourceArms: ((first: Int, binding: EngineInvocation) -> List<PortfolioArmFactory>)? = null,
    presolveBtEdit: ((BacktrackParams) -> BacktrackParams)? = null,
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
    val resolvedScenario = when (val support = scenario.relaxation) {
        PortfolioRelaxationSupport.None -> scenario.withLp(lpTuning = tuning.lp)
        is LpPortfolioSupport ->
            if (support.lpTuning == tuning.lp) scenario else scenario.withLp(support.lpCeiling, tuning.lp)
        else -> scenario
    }
    val repairArm = numericalRepair?.let {
        NumericalRepairArm.admit(problem, resolvedScenario, objective, it, cancellation, tuning, onEvent)
    }
    val buildScenario = presolveBtEdit?.let {
        resolvedScenario.copy(btEdit = composeBtEdit(it, resolvedScenario.btEdit))
    } ?: resolvedScenario
    val finiteFactories = PortfolioBuilder.armFactories(
        problem, buildScenario, binding, objective, null, null, onEvent, profile, sourceHints,
        weightedSource = weightedSource, weightedCancellation = cancellation, scorer = scorer,
        localSearchTuning = tuning.localSearch, backtrackTuning = tuning.backtrack,
    )
    val roster = finiteFactories + listOfNotNull(repairArm?.factory(preparedPlan, finiteFactories.size))
    // A continuous LP has one root and no branch for another copy of the same recipe to steal.
    val rootOnly = resolvedScenario.cores > 1 && profile.problemClass == ProblemClass.Continuous &&
        (resolvedScenario.btPool?.size ?: 1) == 1 && isLinearBnbModel(problem) &&
        !problem.statesRealChoices() && roster.singleLpRecipe()
    val engines = if (rootOnly) roster.take(1) else roster
    val sourceFactories = sourceArms?.invoke(engines.size, binding).orEmpty()
    val singleLane = rootOnly ||
        (resolvedScenario.automaticLocalSearch && profile.problemClass == ProblemClass.Continuous && engines.size == 1)
    return routePortfolio(
        preparedPlan.planView,
        engines + sourceFactories,
        PortfolioInvocationControls(
            parallelism = if (singleLane) 1 else resolvedScenario.cores, workerSeed = resolvedScenario.seed,
            cancellation = cancellation, nodeBudget = resolvedScenario.nodeBudget,
            baseSliceWork = resolvedScenario.sliceWork, maxSliceWork = resolvedScenario.maxSliceWork,
            explicitMaxSliceWork = tuning.portfolio.explicitMaxSliceWork ||
                resolvedScenario.maxSliceWork != DEFAULT_MAX_SLICE_WORK,
            sliceGrowth = resolvedScenario.sliceGrowth, phaseRetention = resolvedScenario.phaseRetention,
            reseedStaleThreshold = resolvedScenario.reseedStaleThreshold, reproducible = resolvedScenario.reproducible,
            onProgress = if (resolvedScenario.reportPortfolioProgress) { event ->
                onEvent?.invoke("portfolio", SearchEvent.PortfolioDiagnostic(event))
            } else null,
            diagnostics = resolvedScenario.diagnosticWorkLimit?.let { limit ->
                PortfolioDiagnostics(limit, resolvedScenario.seed) { event ->
                    onEvent?.invoke("portfolio", SearchEvent.PortfolioDiagnostic(event))
                }
            },
        ),
        identity,
        when {
            weightedSource != null -> finiteWitnessVerifier(problem, null, cancellation)
            scorer != null -> scoreVerifier(scorer)
            else -> CandidateVerifier.trusting()
        },
        binding, objective, onFault, optimizationIncumbents = weightedIncumbents ?: repairArm?.incumbents,
    ) { workers ->
        val arms = workers.map { it.backtrackArm }
        val facts = ProblemFacts.of(problem, profile, resolvedScenario.relaxation, objective, weightedSource, scorer)
        val wholeRun = clausalProofShares(resolvedScenario, profile, arms).orElse {
            maxSatCoreShares(resolvedScenario, profile, workers).orElse {
                linearMipLpShares(
                    resolvedScenario, profile, facts, arms, problem.continuousMajority, problem.binaryIntegers,
                )
            }
        }
        val finitePre = if (wholeRun.isEmpty()) {
            continuousLpShares(
                resolvedScenario, profile, arms, objective, problem.continuousMajority, problem.binaryIntegers,
            ).orElse { booleanIncumbentShares(workers) }
        } else DoubleArray(0)
        val probes = if (resolvedScenario.engine == EngineMix.MIXED && resolvedScenario.kind == Kind.COP &&
            resolvedScenario.btPool == null && resolvedScenario.lsPool == null && profile.realColumns &&
            !facts.mixedIntegerLinear && !resolvedScenario.explicitArms
        ) workers.indices.filter { arms[it] == BacktrackArm.LpDefault }.toSet() else emptySet()
        PortfolioInvocationPolicy(
            profile, wholeRun, repairArm?.reserve(workers, finitePre) ?: finitePre,
            reserveBeforeIncumbentOnly = false, probes = probes,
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

internal val PortfolioScenario.customArms: Boolean
    get() = btPool != null || lsPool != null || btEdit != null || annotationArm != null

private fun soloShare(size: Int, arm: Int, share: Double): DoubleArray =
    if (arm < 0) DoubleArray(0) else DoubleArray(size).also { it[arm] = share }

internal fun booleanIncumbentShares(workers: List<PortfolioWorker>): DoubleArray {
    if (workers.none { it.auxiliaryProof }) return DoubleArray(0)
    val complete = workers.indices.filter {
        workers[it].family == ArmFamily.Backtrack && !workers[it].auxiliaryProof &&
            !workers[it].improvementOnly && !workers[it].standbyForLp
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
    if (!scenario.relaxation.boundingEnabled) return DoubleArray(0)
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
): DoubleArray {
    if (scenario.kind != Kind.COP || scenario.engine != EngineMix.MIXED ||
        profile.problemClass == ProblemClass.Sat || scenario.btPool != null || scenario.lsPool != null
    ) {
        return DoubleArray(0)
    }
    if (!facts.integerLinear && !facts.mixedIntegerLinear && !facts.pseudoBooleanLinear) return DoubleArray(0)
    if (facts.mixedIntegerLinear && continuousMajority && !binaryIntegers) return DoubleArray(0)
    if (!scenario.relaxation.boundingEnabled) return DoubleArray(0)
    return soloShare(arms.size, arms.indexOf(BacktrackArm.LpDefault), LINEAR_MIP_LP_SHARE)
}

private inline fun DoubleArray.orElse(fallback: () -> DoubleArray): DoubleArray =
    if (isNotEmpty()) this else fallback()
