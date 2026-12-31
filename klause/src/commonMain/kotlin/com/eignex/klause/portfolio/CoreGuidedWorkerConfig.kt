package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.backtrack.LpBacktrackRelaxationProvider
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.meta.coreguided.CORE_CONTINUATION_INITIAL_MILLIS
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.meta.coreguided.CoreGuidedSolver
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.SharingChannel

internal data class CoreGuidedWorkerConfig(
    private val nodeBudget: NodeBudget? = null,
    private val maximumWork: Long? = null,
    private val maximumMillis: Long? = null,
    private val coreRefinement: CoreRefinementMode = CoreRefinementMode.AUTO,
    private val continueProductive: Boolean = false,
    private val numericalLp: Boolean = false,
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
    private val edit: ((BacktrackParams) -> BacktrackParams)? = null,
) : WorkerConfig {
    override val label: String get() = "core-guided"
    override fun withNodeBudget(budget: NodeBudget): WorkerConfig = copy(nodeBudget = budget)

    override fun withCoreRefinement(mode: CoreRefinementMode): CoreGuidedWorkerConfig = copy(coreRefinement = mode)

    override fun withNumericalLp(): CoreGuidedWorkerConfig = copy(numericalLp = true)

    fun withBacktrackTuning(tuning: BacktrackTuning): CoreGuidedWorkerConfig = copy(backtrackTuning = tuning)

    fun withLpTuning(tuning: LpTuning): CoreGuidedWorkerConfig = copy(lpTuning = tuning)

    internal fun withActiveTimeLimit(): CoreGuidedWorkerConfig =
        copy(maximumMillis = CORE_CONTINUATION_INITIAL_MILLIS, continueProductive = true)

    internal fun withWorkLimit(limit: Long): CoreGuidedWorkerConfig =
        copy(maximumWork = limit, maximumMillis = null, continueProductive = true)

    override fun materializeScored(site: WorkerSite, scorer: ObjectiveScorer): PortfolioWorker = rejectScore()

    override fun materialize(
        site: WorkerSite,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
    ): PortfolioWorker {
        val problem = site.problem
        val sourceObjective = requireNotNull(objective)
        val identity = ModelIdentity.of(problem, sourceObjective)
        val matched = site.poolsFor(identity)
        val workerLabel = "bt/$label"
        val base = BacktrackPresets.satOptimized(
            site.seed + 1000L + site.index, inprocess = false, onEvent = site.eventsFrom(workerLabel),
        )
        var params = (edit?.invoke(base) ?: base).copy(nodeBudget = nodeBudget)
        lateinit var worker: PortfolioWorker
        val meter = SharingMeter()
        matched?.clauses?.let { clauses ->
            params = params.copy(
                clauseExchange = PoolClauseExchange(
                    clauses,
                    origin = site.index,
                    tally = matched.contributions,
                    skipPermanent = true,
                    shareGlobalNogoods = false,
                    meter = meter,
                    maxExportBoolVars = problem.numBoolVars,
                ),
            )
        }
        matched?.bounds?.let { bounds ->
            params = params.copy(objectiveLowerBoundSink = { value ->
                val invocation = worker.evidenceInvocation?.takeIf { worker.sharingInvocation != null }
                if (invocation != null) {
                    meter.exported(SharingChannel.Floor, 1)
                    val raise = bounds.publish(CompletedEnginePublication.ObjectiveBound(invocation, value))
                    matched.contributions.note(Contribution.Floor, site.index, raise)
                }
            })
        }
        matched?.solutions?.let {
            params = params.copy(
                improvedSolutionSink = incumbentSink(matched, identity, meter, params.cancellation) { worker },
            )
        }
        worker = PortfolioWorker.of(
            workerLabel,
            site.armId,
            CoreGuidedSolver(
                problem,
                LpBacktrackRelaxationProvider(
                    LpSolveContext.forProblem(problem, numericalLp, tuning = lpTuning.engine),
                    lpTuning,
                ),
                maximumWork,
                maximumMillis,
                coreRefinement,
                continueProductive,
                nativeWatchProjection = matched?.nativeProjection,
                backtrackTuning = backtrackTuning,
            ).session(),
            params,
            sourceObjective,
            withBound = { parameters, supplier -> parameters.copy(objectiveBoundSupplier = supplier) },
        ).bindEvidence(identity, provesResults = CoreGuidedSearch.scalarProofs(problem, sourceObjective)).also {
            it.auxiliaryProof = maximumWork != null || maximumMillis != null
            it.sharedPools = matched
            it.sharingMeter = meter
            it.sharing = sharingOf(matched, sourceObjective, params = null)
        }
        return worker
    }
}
