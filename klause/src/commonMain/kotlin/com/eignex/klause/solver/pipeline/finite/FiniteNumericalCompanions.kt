@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.linear.LinearAuthorityInvocation
import com.eignex.klause.bnb.linear.verifyTerminal
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.CompanionRole
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LINEAR_MIP_COP_DEFAULT_ARMS
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.WorkerConstructionCost
import com.eignex.klause.portfolio.WorkerEligibility
import com.eignex.klause.portfolio.WorkerFragment
import com.eignex.klause.portfolio.WorkerObjectiveView
import com.eignex.klause.portfolio.WorkerProofAuthority
import com.eignex.klause.portfolio.WorkerRequirements
import com.eignex.klause.portfolio.binaryIntegers
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.neighborhood.COMPANION_SLICE_WORK
import com.eignex.klause.solver.neighborhood.JointLinearRepair
import com.eignex.klause.solver.neighborhood.JointRepairObservation
import com.eignex.klause.solver.neighborhood.exactNeighborhoodWorker
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.objective.floorDouble
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.source.autoArms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

private fun isAutomaticCompanionArmCount(scenario: PortfolioScenario): Boolean =
    scenario.arms == autoArms(scenario.cores) ||
        (scenario.cores == 1 && scenario.arms == LINEAR_MIP_COP_DEFAULT_ARMS)

internal fun finiteNumericalCompanionEligibility(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
    params: TheoryParams,
): WorkerEligibility {
    val cost = WorkerConstructionCost(problem.numIntVars.toLong() + problem.numRealVars, problem.factors.size,
        lpWorkLimit = params.sourceLpWorkLimit / 2, allocationLimit = params.sourceLpAllocationLimit / 2,
        activeMillis = scenario.companionActiveMillis,
        sliceMillis = FINITE_NUMERICAL_COMPANION_SLICE_MS,
        sliceWork = COMPANION_SLICE_WORK,
        maxColumns = FINITE_NUMERICAL_COMPANION_MAX_COLUMNS,
        maxFactors = FINITE_NUMERICAL_COMPANION_MAX_FACTORS)
    val requirements = WorkerRequirements(
        WorkerFragment.AFFINE_BINARY_MIXED,
        WorkerObjectiveView.CANONICAL, WorkerProofAuthority.CHECKED_TERMINALS, cost)
    val declines = buildList {
        if (scenario.kind != Kind.COP || objective == null) add("canonical-objective-required")
        if (scenario.engine != EngineMix.MIXED) add("mixed-pool-required")
        if (scenario.explicitArms || !isAutomaticCompanionArmCount(scenario) || scenario.btPool != null ||
            scenario.lsPool != null || scenario.btEdit != null || scenario.annotationArm != null
        ) add("explicit-finite-recipe")
        if (problem.numIntVars == 0 || problem.numRealVars == 0 || problem.numBoolVars != 0) {
            add("integer-continuous-fragment-required")
        }
        if (!problem.binaryIntegers) {
            add("binary-integers-required")
        }
        if (cost.columns <= requireNotNull(cost.maxColumns) && (0 until problem.numIntVars).any {
                !problem.intBounds.hasLower(it) || !problem.intBounds.hasUpper(it)
            }) {
            add("finite-integer-bounds-required")
        }
        if (cost.columns > requireNotNull(cost.maxColumns) || cost.factors > requireNotNull(cost.maxFactors)) {
            add("construction-size-limit")
        }
        if (!scenario.lpCeiling.resolved(LpTechnique.BOUNDING)) add("lp-bounding-disabled")
        if (scenario.diagnosticWorkLimit != null) add("numerical-work-schedule-unsupported")
    }
    return WorkerEligibility(requirements, declines)
}

internal fun numericalJointRepairEligibility(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
    params: TheoryParams,
): WorkerEligibility {
    val cost = WorkerConstructionCost(
        problem.numIntVars.toLong() + problem.numBoolVars + problem.numRealVars, problem.factors.size,
        lpWorkLimit = params.sourceLpWorkLimit, allocationLimit = params.sourceLpAllocationLimit,
        activeMillis = scenario.companionActiveMillis,
        sliceMillis = COMPANION_DEFAULT_SLICE_LIMIT.inWholeMilliseconds,
        sliceWork = COMPANION_SLICE_WORK,
    )
    val requirements = WorkerRequirements(
        WorkerFragment.AFFINE_MIXED, WorkerObjectiveView.CANONICAL, WorkerProofAuthority.WITNESS_ONLY, cost)
    val declines = buildList {
        if (scenario.kind != Kind.COP || objective == null) add("canonical-objective-required")
        if (scenario.engine != EngineMix.MIXED) add("mixed-pool-required")
        // An explicit recipe names its whole worker set.
        if (scenario.explicitArms || !isAutomaticCompanionArmCount(scenario) || scenario.btPool != null ||
            scenario.lsPool != null || scenario.btEdit != null || scenario.annotationArm != null
        ) add("explicit-finite-recipe")
        // Without both parts there is no residual for the LP to complete.
        if (problem.numIntVars + problem.numBoolVars == 0 || problem.numRealVars == 0) {
            add("integer-continuous-fragment-required")
        }
        // The LP has no row for any other relation, so its completions would ignore the constraint.
        if (problem.factors.any { !it.statesLinearRows }) add("linear-rows-required")
        // The LP completes the reals of every neighborhood.
        if (!scenario.lpCeiling.resolved(LpTechnique.BOUNDING)) add("lp-bounding-disabled")
        // The diagnostic schedule replays deterministic work, which this worker's elapsed budget does not provide.
        if (scenario.diagnosticWorkLimit != null) add("numerical-work-schedule-unsupported")
    }
    return WorkerEligibility(requirements, declines)
}

private val Factor.statesLinearRows: Boolean
    get() = when (val form = if (this is Linear && isImplied) guardedForm else linearForm) {
        is LinearForm.Conjunction, is LinearForm.Disjunction -> form.rows.isNotEmpty()
        is LinearForm.Relaxation, null -> false
    }

internal fun TheoryParams.withinCost(
    cost: WorkerConstructionCost, slot: PortfolioWorkerSlot, stop: ExecutionControl,
): TheoryParams = copy(
    randomSeed = slot.seed, nodeBudget = slot.nodeBudget,
    cancellation = stop or cancellation or slot.cancellation,
    sourceLpWorkLimit = requireNotNull(cost.lpWorkLimit),
    sourceLpAllocationLimit = requireNotNull(cost.allocationLimit),
)

internal class FiniteNumericalCompanions private constructor(
    private val model: BakedProblem,
    private val objective: LinearObjective,
    private val context: SourceProofContext,
    private val params: TheoryParams,
    private val cancellation: ExecutionControl,
    private val cost: WorkerConstructionCost,
    private val onComparison: ((SearchEvent.CompanionComparison) -> Unit)? = null,
    private val onObservation: ((Long, JointRepairObservation) -> Unit)? = null,
    private val reproducible: Boolean = false,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
) {
    class Preparation(val companions: FiniteNumericalCompanions?, val elapsedNanos: Long)

    val incumbents = PortfolioIncumbents.exact(objective)
    private val bound = AtomicReference<SourceEvidence?>(null)
    val objectiveBound: SourceEvidence? get() = bound.load()

    fun factories(plan: PreparedSourcePlan, firstArm: Int, sharePoints: Boolean = true,
        gap: OptimalityGap? = null,
    ): List<PortfolioArmFactory> {
        val identity = ModelIdentity.of(model, objective)
        val binding = EngineInvocation(plan, identity, objective)
        fun factory(arm: Int, family: ArmFamily, create: (PortfolioWorkerSlot) -> PortfolioWorker) =
            PortfolioArmFactory(plan, arm, family,
                binding = {
                    SourceWorkerBinding(binding, sharingInvocation = binding,
                        provesResults = it.permitsSourceProofs)
                }, create = create)
        return listOf(
            factory(firstArm, ArmFamily.Backtrack) { slot ->
                lateinit var worker: PortfolioWorker
                worker = PortfolioWorker.ofMinimize(FiniteCompanionArms.NUMERICAL_TRAVERSAL, firstArm, resumable = {
                    val limits = params.withinCost(cost, slot, cancellation)
                    val search = numericalSearch(limits, worker, context, sharePoints, gap)
                    BoundedCompanionSearch(search, "finiteNumericalCompanion",
                        activeLimit = requireNotNull(cost.activeMillis).milliseconds,
                        sliceLimit = requireNotNull(cost.sliceMillis).milliseconds,
                        activeWorkLimit = if (reproducible) {
                            companionWorkAllowance(requireNotNull(cost.activeMillis))
                        } else null)
                }) { _, _, _, _ -> error("numerical companion runs only by slice") }.bindEvidence(identity)
                worker.companionRole = CompanionRole.NumericalTraversal
                worker
            },
            factory(firstArm + 1, ArmFamily.LocalSearch) { slot ->
                lateinit var companion: PortfolioWorker
                val limits = params.withinCost(cost, slot, cancellation)
                val worker = repairWorker(
                    slot, firstArm + 1, limits, context, sharePoints,
                ) { companion }
                companion = PortfolioWorker.ofMinimize(FiniteCompanionArms.JOINT_REPAIR, firstArm + 1,
                    countsInstructions = true,
                    resumable = {
                        val search = requireNotNull(worker.newResumableSearch(incumbents::bound))
                        BoundedCompanionSearch(search,
                            "finiteJointCompanion", activeLimit = requireNotNull(cost.activeMillis).milliseconds,
                            activeWorkLimit = if (reproducible) {
                                companionWorkAllowance(requireNotNull(cost.activeMillis))
                            } else null)
                    }) { _, _, _, _ -> error("joint companion runs only by slice") }
                    .bindEvidence(identity, provesResults = false)
                companion.companionRole = CompanionRole.JointRepair
                companion
            },
        )
    }

    private fun repairWorker(slot: PortfolioWorkerSlot, arm: Int, limits: TheoryParams,
        context: SourceProofContext, sharePoints: Boolean, companion: () -> PortfolioWorker): PortfolioWorker {
        var readVersion = 0L
        var importedVersion = 0L
        val repair = slot.own(JointLinearRepair(model, context, objective, limits,
            boundOrdered = true, external = {
                sharedIncumbent(companion(), sharePoints) { readVersion = it }
            }, onIncumbentImport = {
                importedVersion = readVersion
                companion().observeLifecycle(PortfolioLifecycleKind.INCUMBENT_IMPORTED, importedVersion)
            }, onIncumbentUse = {
                companion().observeLifecycle(PortfolioLifecycleKind.INCUMBENT_CONSUMED, importedVersion)
            }, publicationLifetime = limits.cancellation or limits.timeout, observeExternalIncumbents = true,
            onObservation = onObservation?.let { report -> { observation -> report(slot.seed, observation) } },
            onComparison = onComparison?.let { report ->
                { comparison ->
                    val pool = incumbents.exchange.current()
                    val candidate = comparison.candidateValue
                    val standing = pool?.objective
                    val disposition = if (comparison.phase != "discovery" || candidate == null)
                        comparison.disposition else when {
                        standing == null -> "pool-empty"
                        candidate < standing -> "improving"
                        candidate == standing -> "tied"
                        else -> "dominated"
                    }
                    val version = comparison.seedVersion ?: if (comparison.phase == "external") readVersion else 0L
                    report(SearchEvent.CompanionComparison(comparison.condition, comparison.phase,
                        version, pool?.version ?: 0L,
                        standing?.toString(), comparison.rawValue?.toString(), comparison.completedValue?.toString(),
                        comparison.cutoff?.toString(), candidate?.toString(), disposition))
                }
            },
            bnbTuning = bnbTuning,
            lpTuning = lpTuning))
        return exactNeighborhoodWorker(FiniteCompanionArms.JOINT_REPAIR, arm, ArmFamily.LocalSearch, objective,
            limits.cancellation, limits.timeout, { repair.exhausted },
            open = { repair.search(adaptive = false, seed = slot.seed) })
    }

    private fun sharedIncumbent(worker: PortfolioWorker, sharePoints: Boolean, onVersion: (Long) -> Unit): Sample? {
        if (!sharePoints) return null
        return incumbents.exchange.current()?.also {
            onVersion(it.version)
            worker.observeLifecycle(PortfolioLifecycleKind.INCUMBENT_READ, it.version)
        }?.assignment
    }

    private fun numericalSearch(limits: TheoryParams, worker: PortfolioWorker,
        context: SourceProofContext, sharePoints: Boolean, gap: OptimalityGap?): ResumableSearch =
        object : ResumableSearch {
            private var readVersion = 0L
            private var importedVersion = 0L
            private val search = LinearAuthorityInvocation(context, limits, boundOrdered = true,
                external = { sharedIncumbent(worker, sharePoints) { readVersion = it } }, onIncumbentImport = {
                    importedVersion = readVersion
                    worker.observeLifecycle(PortfolioLifecycleKind.INCUMBENT_IMPORTED, importedVersion)
                }, onIncumbentUse = {
                    worker.observeLifecycle(PortfolioLifecycleKind.INCUMBENT_CONSUMED, importedVersion)
                }, observeExternalIncumbents = true,
                gap = gap, useSourceGap = false,
                proofLearning = true,
                solveContext = { LpSolveContext.Production.copy(tuning = lpTuning.engine) },
                bnbTuning = bnbTuning,
                lpTuning = lpTuning)
            private var result: MinimizeResult? = null
            private var closed = false
            override val isDone: Boolean get() = result != null
            override val stats get() = search.stats
            override val work: Long get() = search.work

            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult? {
                result?.let { return it }
                val finished = search.runSlice(global, sliceMillis, sliceNodes) { sample, value ->
                    onIncumbent(MinimizeResult.BestFound(sample, value.toDouble(),
                        TerminationReason.BudgetExhausted, stats))
                }.also { bound.store(search.objectiveBound) } ?: return null
                val original = LinearOptimizationResult(context.scope, finished.terminal, finished.bound,
                    finished.incumbent, finished.value, finished.reason, finished.stats, context.semantics,
                    finished.gapClosed)
                result = finiteNumericalCompletion(
                    original, context, global or limits.cancellation or limits.timeout, gap)
                return result
            }

            override fun close() {
                if (closed) return
                closed = true
                bound.store(search.objectiveBound)
                search.close()
            }
        }

    companion object {
        fun prepare(model: BakedProblem, objective: LinearObjective, params: TheoryParams,
            cancellation: ExecutionControl, cost: WorkerConstructionCost,
            clock: TimeSource = TimeSource.Monotonic,
            onComparison: ((SearchEvent.CompanionComparison) -> Unit)? = null,
            onObservation: ((Long, JointRepairObservation) -> Unit)? = null,
            reproducible: Boolean = false,
            bnbTuning: BnbTuning = BnbTuning.DEFAULT,
            lpTuning: LpTuning = LpTuning.DEFAULT,
        ): Preparation {
            val started = clock.markNow()
            val context = captureContext(model, objective, cancellation)
            val companions = context?.let {
                FiniteNumericalCompanions(model, objective, it, params, cancellation, cost,
                    onComparison = onComparison,
                    onObservation = onObservation,
                    reproducible = reproducible,
                    bnbTuning = bnbTuning,
                    lpTuning = lpTuning)
            }
            return Preparation(companions, started.elapsedNow().inWholeNanoseconds)
        }

        private fun captureContext(model: BakedProblem, objective: LinearObjective,
            cancellation: ExecutionControl): SourceProofContext? =
            model.linearAuthorityContext(objective, ObjectiveSense.MINIMIZE, cancellation,
                numericalIndicators = true)
    }
}

internal fun finiteNumericalCompletion(result: LinearOptimizationResult, context: SourceProofContext,
    cancellation: ExecutionControl, gap: OptimalityGap? = null): MinimizeResult {
    // A verified relaxation proof uses the finite working coordinates and objective.
    if (result.verifyTerminal(context, cancellation, gap = gap) is Verification.Accepted) {
        if (result.gapClosed) {
            val bound = ((requireNotNull(result.bound).claim as SourceClaim.Bound).value as SourceValue.Rational).value
            val proved = gap?.proved(bound) ?: bound
            val value = requireNotNull(result.value)
            return MinimizeResult.Optimal(requireNotNull(result.incumbent), value.toDouble(),
                result.stats, result.evidence, gapBound = proved.takeIf { it < value }?.floorDouble())
        }
        when (val claim = result.terminal?.claim) {
            is SourceClaim.Optimal -> return MinimizeResult.Optimal(claim.sample,
                requireNotNull((claim.value as? SourceValue.Rational)?.value)
                    .toDouble(), result.stats)
            SourceClaim.Refutation -> return MinimizeResult.Infeasible(stats = result.stats)
            else -> Unit
        }
    }
    val point = result.incumbent
    val value: BigFraction? = result.value
    val reason = if (result.reason == TerminationReason.SearchExhausted) {
        TerminationReason.Unsupported
    } else result.reason
    return if (point == null || value == null) MinimizeResult.Unknown(reason, result.stats)
    else MinimizeResult.BestFound(point, value.toDouble(), reason, result.stats)
}
