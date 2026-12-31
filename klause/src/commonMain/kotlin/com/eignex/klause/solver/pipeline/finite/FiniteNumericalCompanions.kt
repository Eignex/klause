@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.bnb.linear.LinearAuthorityInvocation
import com.eignex.klause.bnb.linear.verifyTerminal
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.evidence.rationalBound
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.CompanionRole
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.WorkerConstructionCost
import com.eignex.klause.portfolio.neighborhoodAlnsWorker
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.neighborhood.JointLinearRepair
import com.eignex.klause.solver.neighborhood.NumericalJointRepair
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.floorDouble
import com.eignex.util.numbers.BigFraction
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.time.Duration.Companion.milliseconds

internal class FiniteNumericalCompanions(
    private val model: BakedProblem,
    private val objective: LinearObjective,
    private val context: SourceProofContext?,
    private val options: FiniteNumericalOptions,
    private val cancellation: ExecutionControl,
    private val cost: WorkerConstructionCost,
    private val scenario: PortfolioScenario,
    private val tuning: EngineTuning,
    private val onEvent: ((String, SearchEvent) -> Unit)?,
) {
    val hasTraversal: Boolean get() = context != null
    val incumbents = PortfolioIncumbents.exact(objective)
    private val bound = AtomicReference<SourceEvidence?>(null)
    val objectiveBound: SourceEvidence? get() = bound.load()

    private fun limits(slot: PortfolioWorkerSlot): TheoryParams = options.params.copy(
        randomSeed = slot.seed, nodeBudget = slot.nodeBudget,
        cancellation = cancellation or options.params.cancellation or slot.cancellation,
        sourceLpWorkLimit = requireNotNull(cost.lpWorkLimit),
        sourceLpAllocationLimit = requireNotNull(cost.allocationLimit),
    )

    fun factories(plan: PreparedSourcePlan, firstArm: Int, sharePoints: Boolean = true): List<PortfolioArmFactory> {
        val identity = ModelIdentity.of(model, objective)
        val binding = EngineInvocation(plan, identity, objective)
        fun factory(arm: Int, role: CompanionRole): PortfolioArmFactory {
            val traversal = role == CompanionRole.NumericalTraversal
            val family = if (traversal) ArmFamily.Backtrack else ArmFamily.Lns
            val label = if (traversal) FiniteCompanionArms.NUMERICAL_TRAVERSAL else FiniteCompanionArms.JOINT_REPAIR
            val prefix = when {
                traversal -> "finiteNumericalCompanion"
                hasTraversal -> "finiteJointCompanion"
                else -> "finiteNumericalJointRepair"
            }
            return PortfolioArmFactory(plan, arm, family, binding = {
                SourceWorkerBinding(binding, sharingInvocation = binding, provesResults = traversal)
            }) { slot ->
                lateinit var worker: PortfolioWorker
                val repair = if (traversal) null else repairWorker(slot, arm, sharePoints) { worker }
                worker = PortfolioWorker.ofMinimize(label, arm, countsInstructions = !traversal, resumable = {
                    val search = if (repair == null) {
                        numericalSearch(limits(slot), requireNotNull(context), SharedPoint(sharePoints) { worker })
                    } else requireNotNull(repair.newResumableSearch(incumbents::bound))
                    val active = requireNotNull(cost.activeMillis)
                    BoundedCompanionSearch(search, prefix, activeLimit = active.milliseconds,
                        sliceLimit = if (traversal) requireNotNull(cost.sliceMillis).milliseconds else
                            COMPANION_DEFAULT_SLICE_LIMIT,
                        activeWorkLimit = if (scenario.reproducible) companionWorkAllowance(active) else null)
                }) { _, _, _, _ -> error("$label runs only by slice") }
                    .bindEvidence(identity, provesResults = traversal)
                worker.companionRole = role
                worker
            }
        }
        return buildList {
            if (hasTraversal) add(factory(firstArm, CompanionRole.NumericalTraversal))
            add(factory(firstArm + size, CompanionRole.JointRepair))
        }
    }

    private inner class SharedPoint(private val enabled: Boolean, private val worker: () -> PortfolioWorker) {
        var readVersion = 0L
            private set
        private var importedVersion = 0L

        fun read(): Sample? {
            if (!enabled) return null
            return incumbents.exchange.current()?.also {
                readVersion = it.version
                worker().observeLifecycle(PortfolioLifecycleKind.INCUMBENT_READ, readVersion)
            }?.assignment
        }

        fun imported() {
            importedVersion = readVersion
            worker().observeLifecycle(PortfolioLifecycleKind.INCUMBENT_IMPORTED, importedVersion)
        }

        fun consumed() = worker().observeLifecycle(PortfolioLifecycleKind.INCUMBENT_CONSUMED, importedVersion)
    }

    private fun repairWorker(
        slot: PortfolioWorkerSlot, arm: Int, sharePoints: Boolean, companion: () -> PortfolioWorker,
    ): PortfolioWorker {
        val limits = limits(slot)
        val label = FiniteCompanionArms.JOINT_REPAIR
        if (context == null) {
            val instructions = (scenario.maxSliceWork * LS_INSTRUCTIONS_PER_WORK).toLong().coerceAtLeast(1L)
            val repair = NumericalJointRepair(model, objective, limits, requireNotNull(options.numericalRepairCheck),
                maximumSliceInstructions = instructions, tuning = tuning) { incumbents.exchange.current()?.assignment }
            return neighborhoodAlnsWorker(label, arm, ArmFamily.Lns, objective,
                limits.cancellation, limits.timeout, { repair.exhausted }, open = repair::neighborhood)
        }
        val point = SharedPoint(sharePoints, companion)
        val repair = slot.own(JointLinearRepair(model, context, objective, limits,
            boundOrdered = true, external = point::read, onIncumbentImport = point::imported,
            onIncumbentUse = point::consumed, publicationLifetime = limits.cancellation or limits.timeout,
            observeExternalIncumbents = true,
            onComparison = onEvent?.let { report ->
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
                    val version = comparison.seedVersion
                        ?: if (comparison.phase == "external") point.readVersion else 0L
                    report(label, SearchEvent.CompanionComparison(comparison.condition, comparison.phase,
                        version, pool?.version ?: 0L,
                        standing?.toString(), comparison.rawValue?.toString(), comparison.completedValue?.toString(),
                        comparison.cutoff?.toString(), candidate?.toString(), disposition))
                }
            },
            tuning = tuning))
        return neighborhoodAlnsWorker(label, arm, ArmFamily.Lns, objective,
            limits.cancellation, limits.timeout, { repair.exhausted },
            open = { repair.search(seed = slot.seed) })
    }

    private fun numericalSearch(
        limits: TheoryParams, context: SourceProofContext, point: SharedPoint,
    ): ResumableSearch =
        object : ResumableSearch {
            private val gap = scenario.optimalityGap
            private val search = LinearAuthorityInvocation(context, limits, boundOrdered = true,
                external = point::read, onIncumbentImport = point::imported, onIncumbentUse = point::consumed,
                observeExternalIncumbents = true,
                gap = gap, useSourceGap = false,
                proofLearning = true,
                solveContext = { LpSolveContext.Production.copy(tuning = tuning.lp.engine) },
                bnbTuning = tuning.bnb,
                lpTuning = tuning.lp)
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
}

internal fun finiteNumericalCompletion(result: LinearOptimizationResult, context: SourceProofContext,
    cancellation: ExecutionControl, gap: OptimalityGap? = null): MinimizeResult {
    // A verified relaxation proof uses the finite working coordinates and objective.
    if (result.verifyTerminal(context, cancellation, gap = gap) is Verification.Accepted) {
        if (result.gapClosed) {
            val bound = requireNotNull(result.bound?.rationalBound)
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
