package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.meta.coreguided.CoreGuidedSolver
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.stats.SharingChannel

internal class CoreGuidedWorkerConfig(
    private val nodeBudget: NodeBudget? = null,
    private val maximumWork: Long? = null,
    private val maximumMillis: Long? = null,
    private val coreRefinement: CoreRefinementMode = CoreRefinementMode.AUTO,
    private val continueProductive: Boolean = false,
    private val numericalLp: Boolean = false,
    private val edit: ((BacktrackParams) -> BacktrackParams)? = null,
) : WorkerConfig {
    override val label: String get() = "core-guided"
    override fun withNodeBudget(budget: NodeBudget): WorkerConfig =
        CoreGuidedWorkerConfig(
            budget, maximumWork, maximumMillis, coreRefinement, continueProductive, numericalLp, edit,
        )

    override fun withCoreRefinement(mode: CoreRefinementMode): CoreGuidedWorkerConfig =
        CoreGuidedWorkerConfig(nodeBudget, maximumWork, maximumMillis, mode, continueProductive, numericalLp, edit)

    override fun withNumericalLp(): CoreGuidedWorkerConfig =
        CoreGuidedWorkerConfig(nodeBudget, maximumWork, maximumMillis, coreRefinement, continueProductive, true, edit)

    internal fun withActiveTimeLimit(): CoreGuidedWorkerConfig =
        CoreGuidedWorkerConfig(nodeBudget, maximumWork, 2_000L, coreRefinement, true, numericalLp, edit)

    internal fun withWorkLimit(limit: Long): CoreGuidedWorkerConfig =
        CoreGuidedWorkerConfig(nodeBudget, limit, null, coreRefinement, false, numericalLp, edit)

    override fun materializeScored(
        problem: BakedProblem,
        scorer: ObjectiveScorer,
        index: Int,
        armId: Int,
        seed: Long,
        lsLambda: Double,
        definitionalSweep: DefinitionalSweep?,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        pools: SharedPools?,
    ): PortfolioWorker = rejectScore()

    override fun materialize(
        problem: BakedProblem,
        index: Int,
        armId: Int,
        seed: Long,
        lsLambda: Double,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
        definitionalSweep: DefinitionalSweep?,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        pools: SharedPools?,
    ): PortfolioWorker {
        val sourceObjective = requireNotNull(objective)
        val identity = ModelIdentity.of(problem, sourceObjective)
        val matched = pools?.takeIf { it.identity?.matches(identity) != false }
        val workerLabel = "bt/$label"
        val event = onEvent?.let { sink -> { value: SearchEvent -> sink(workerLabel, value) } }
        val base = BacktrackPresets.satOptimized(seed + 1000L + index, inprocess = false, onEvent = event)
        var params = (edit?.invoke(base) ?: base).copy(nodeBudget = nodeBudget)
        lateinit var worker: PortfolioWorker
        val meter = SharingMeter()
        matched?.bounds?.let { bounds ->
            params = params.copy(objectiveLowerBoundSink = { value ->
                val invocation = worker.evidenceInvocation?.takeIf { worker.sharingInvocation != null }
                if (invocation != null) {
                    meter.exported(SharingChannel.Floor, 1)
                    val raise = bounds.publish(CompletedEnginePublication.ObjectiveBound(invocation, value))
                    matched.contributions.note(Contribution.Floor, index, raise)
                }
            })
        }
        worker = PortfolioWorker.of(
            workerLabel,
            armId,
            CoreGuidedSolver(
                problem, LpSolveContext.forProblem(problem, numericalLp), maximumWork, maximumMillis, coreRefinement,
                continueProductive, nativeWatchProjection = matched?.nativeProjection,
            ).session(),
            params,
            sourceObjective,
            withBound = if (continueProductive) { parameters, supplier ->
                parameters.copy(objectiveBoundSupplier = supplier)
            } else null,
        ).bindEvidence(identity, provesResults = CoreGuidedSearch.scalarProofs(problem, sourceObjective)).also {
            it.auxiliaryProof = maximumWork != null || maximumMillis != null
            it.sharedPools = matched
            it.sharingMeter = meter
            it.sharing = if (matched?.bounds != null) setOf(Contribution.Floor) else emptySet()
        }
        return worker
    }
}
