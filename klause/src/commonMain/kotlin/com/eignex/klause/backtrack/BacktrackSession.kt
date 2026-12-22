package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.configKey
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.cut.CutExchange
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.StatelessSession
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.ExecutionControl
import kotlin.time.ComparableTimeMark

/**
 * A scoped backtracking session retaining root-valid learned clauses, branching activities, and LP
 * basis state across assumption queries ([push], [pop], [solve], and [satisfyUnderAssumptions]).
 *
 * The backing [problem] remains immutable; only consequences valid without retracted assumptions
 * survive across queries. Changing structural search parameters rebuilds the retained traversal,
 * and [reset] discards it explicitly. Single-threaded: an open stream or resumable handle excludes
 * other operations, scope changes, and [reset] until closed.
 */
class BacktrackSession(override val solver: BacktrackSolver) : StatelessSession<BacktrackParams>(solver) {
    private var retained: RetainedSearch? = null

    /** Discard retained learned clauses, branching activities, and LP basis state; requires an idle session. */
    fun reset() {
        ensureAvailable()
        releaseRetained()
    }

    /** Release the active owner and retained search state; idempotent. */
    @Suppress("TooGenericExceptionCaught") // close must attempt both owner and retained state cleanup
    override fun close() {
        var primary: Throwable? = null
        try {
            super.close()
        } catch (failure: Throwable) {
            primary = failure
        }
        try {
            releaseRetained()
        } catch (failure: Throwable) {
            if (primary == null) primary = failure else if (primary !== failure) primary.addSuppressed(failure)
        }
        primary?.let { throw it }
    }

    override fun solve(params: BacktrackParams): SolveResult = super.solve(params)

    internal override val isRootUnsat: Boolean
        get() = solver.problem.baked is PropagationResult.Unsat || retained?.traversal?.isBaseRootUnsat == true

    @Suppress("TooGenericExceptionCaught") // any search failure discards retained state so later calls start clean
    internal override fun solveScoped(params: BacktrackParams): SolveResult {
        if (params.componentFactory != null) return solver.solve(params)
        val config = RetainedSearchConfig.of(params)
        val existing = retained
        if (existing != null && existing.config != config) releaseRetained()
        if (retained == null && params.cancellation()) return solver.solve(params)

        val sink = SolveStatsSink(backend = "backtrack").also { it.start() }
        val current = retained ?: try {
            openRetained(params, config, sink).also { retained = it }
        } catch (failure: Throwable) {
            releaseRetained(failure)
            throw failure
        }
        return runRetainedQuery(current, params, sink)
    }

    @Suppress("TooGenericExceptionCaught")
    private fun runRetainedQuery(
        current: RetainedSearch,
        params: BacktrackParams,
        sink: SolveStatsSink,
    ): SolveResult = try {
        current.activeCancellation = params.cancellation
        if (current.traversal.initializationCancelled) {
            abortedPreparation(sink, params.cancellation)
        } else {
            current.traversal.rebind(params.assumptions, params, sink)
            if (current.traversal.preparationPending || current.traversal.initializationCancelled) {
                abortedPreparation(sink, params.cancellation)
            } else {
                val outcome = checkNotNull(current.traversal.next()) { "an unsliced traversal never pauses" }
                solver.verdictOf(outcome, params.assumptions, sink)
            }
        }
    } catch (failure: Throwable) {
        releaseRetained(failure)
        throw failure
    }

    private fun abortedPreparation(sink: SolveStatsSink, cancellation: ExecutionControl): SolveResult {
        releaseRetained()
        sink.timedOut = true
        sink.stop()
        val reason = if (cancellation.deadline()?.hasPassedNow() == true) {
            TerminationReason.Timeout
        } else {
            TerminationReason.Cancelled
        }
        return SolveResult.Unknown(reason, sink.snapshot()).withSourceSemantics(solver.problem.semantics)
    }

    private fun openRetained(
        params: BacktrackParams,
        config: RetainedSearchConfig,
        sink: SolveStatsSink,
    ): RetainedSearch = RetainedSearch(config, params.cancellation) { liveCancellation ->
        val rootParams = params.copy(
            assumptions = Assumptions.None,
            cancellation = liveCancellation,
        )
        CpSatisfactionTraversal(
            solver.problem,
            rootParams,
            sink,
            solver.lpSolveContext,
            propagationCancellation = liveCancellation,
            projection = solver.propagationProjection(params.nativeSat ?: true),
            singleModel = true,
            rebindable = true,
        )
    }

    @Suppress("TooGenericExceptionCaught")
    private fun releaseRetained(primary: Throwable? = null) {
        val current = retained ?: return
        retained = null
        try {
            current.traversal.close()
        } catch (closeFailure: Throwable) {
            if (primary != null) {
                if (primary !== closeFailure) primary.addSuppressed(closeFailure)
            } else {
                throw closeFailure
            }
        }
    }
}

private class RetainedSearch(
    val config: RetainedSearchConfig,
    initialCancellation: ExecutionControl,
    buildTraversal: (ExecutionControl) -> CpSatisfactionTraversal,
) {
    var activeCancellation: ExecutionControl = initialCancellation

    private val liveCancellation = object : ExecutionControl() {
        override fun isCancelled(): Boolean = activeCancellation()
        override fun deadline(): ComparableTimeMark? = activeCancellation.deadline()
        override val accounting get() = activeCancellation.accounting
        override val admission get() = admissionFrom(activeCancellation)
        override val workScheduled get() = activeCancellation.workScheduled
        override val stopPolling get() = activeCancellation.stopPolling
    }

    val traversal: CpSatisfactionTraversal = buildTraversal(liveCancellation)
}

private data class RetainedSearchConfig(
    val randomSeed: Long?,
    val variableSelectorKey: Any,
    val valueSelectorKey: Any,
    val lubyRestartBase: Long?,
    val adaptiveRestart: Boolean,
    val emaRestart: Boolean,
    val phaseSaving: Boolean,
    val targetPhasing: Boolean,
    val rephaseInterval: Long,
    val solutionPhasing: Boolean,
    val maxLearnedClauses: Int?,
    val learnedMemoryBytes: Long?,
    val learnedMemoryWork: Long,
    val learnedMemoryScratchBytes: Long,
    val lbdGlueThreshold: Int,
    val tieredLearnedDb: Boolean,
    val midLbdThreshold: Int,
    val vivification: Boolean,
    val vivifyBatch: Int,
    val subsumption: Boolean,
    val subsumeBatch: Int,
    val inprocessingCadence: Int,
    val rootSimplification: Boolean,
    val rootSimplifyBatch: Int,
    val rootProbeBatch: Int,
    val rootProbeWork: Long,
    val inprocessingWork: Long,
    val inprocessingRootWork: Long,
    val inprocessingProbeWork: Long,
    val inprocessingSubsumeWork: Long,
    val inprocessingVivifyWork: Long,
    val inprocessingInterval: Long,
    val inprocessingGrowth: Int,
    val inprocessingCooldown: Long,
    val inprocessingWarmupWork: Long,
    val rootProbeImplications: Boolean,
    val inprocessingProbeInterval: Long,
    val rootProbeBinaryGate: Boolean,
    val rootProbeGeneralGate: Boolean,
    val lpConfig: LpConfig?,
    val lpPlan: LpPlan,
    val lpDirectionalGains: Boolean,
    val lpDirectionalAdvice: Boolean,
    val zeroObjectivePricing: LpZeroObjectivePricing,
    val toleranceCheck: ((Sample) -> Boolean)?,
    val propagationCancelFloor: Int,
    val solveBudgetMillis: Long?,
    val clauseExchange: ClauseExchange?,
    val cutExchange: CutExchange?,
    val pooledIncumbents: IncumbentSource<Sample, Double>?,
    val nativeSat: Boolean?,
    val pbLearning: Boolean?,
    val integerRowLearning: Boolean,
    val integerRowAdmission: Boolean,
    val integerRowReuse: Boolean,
    val arithmeticLearningWork: Long,
    val arithmeticLearningAllocationBytes: Long,
    val costAwarePropagation: Boolean,
) {
    companion object {
        fun of(params: BacktrackParams): RetainedSearchConfig = RetainedSearchConfig(
            randomSeed = params.randomSeed,
            variableSelectorKey = params.variableSelector.configKey(),
            valueSelectorKey = params.valueSelector.configKey(),
            lubyRestartBase = params.lubyRestartBase,
            adaptiveRestart = params.adaptiveRestart,
            emaRestart = params.emaRestart,
            phaseSaving = params.phaseSaving,
            targetPhasing = params.targetPhasing,
            rephaseInterval = params.rephaseInterval,
            solutionPhasing = params.solutionPhasing,
            maxLearnedClauses = params.maxLearnedClauses,
            learnedMemoryBytes = params.learnedMemoryBytes,
            learnedMemoryWork = params.learnedMemoryWork,
            learnedMemoryScratchBytes = params.learnedMemoryScratchBytes,
            lbdGlueThreshold = params.lbdGlueThreshold,
            tieredLearnedDb = params.tieredLearnedDb,
            midLbdThreshold = params.midLbdThreshold,
            vivification = params.vivification,
            vivifyBatch = params.vivifyBatch,
            subsumption = params.subsumption,
            subsumeBatch = params.subsumeBatch,
            inprocessingCadence = params.inprocessingCadence,
            rootSimplification = params.rootSimplification,
            rootSimplifyBatch = params.rootSimplifyBatch,
            rootProbeBatch = params.rootProbeBatch,
            rootProbeWork = params.rootProbeWork,
            inprocessingWork = params.inprocessingWork,
            inprocessingRootWork = params.inprocessingRootWork,
            inprocessingProbeWork = params.inprocessingProbeWork,
            inprocessingSubsumeWork = params.inprocessingSubsumeWork,
            inprocessingVivifyWork = params.inprocessingVivifyWork,
            inprocessingInterval = params.inprocessingInterval,
            inprocessingGrowth = params.inprocessingGrowth,
            inprocessingCooldown = params.inprocessingCooldown,
            inprocessingWarmupWork = params.inprocessingWarmupWork,
            rootProbeImplications = params.rootProbeImplications,
            inprocessingProbeInterval = params.inprocessingProbeInterval,
            rootProbeBinaryGate = params.rootProbeBinaryGate,
            rootProbeGeneralGate = params.rootProbeGeneralGate,
            lpConfig = params.lpConfig,
            lpPlan = params.lpPlan,
            lpDirectionalGains = params.lpDirectionalGains,
            lpDirectionalAdvice = params.lpDirectionalAdvice,
            zeroObjectivePricing = params.zeroObjectivePricing,
            toleranceCheck = params.toleranceCheck,
            propagationCancelFloor = params.propagationCancelFloor,
            solveBudgetMillis = params.solveBudgetMillis,
            clauseExchange = params.clauseExchange,
            cutExchange = params.cutExchange,
            pooledIncumbents = params.pooledIncumbents,
            nativeSat = params.nativeSat,
            pbLearning = params.pbLearning,
            integerRowLearning = params.integerRowLearning,
            integerRowAdmission = params.integerRowAdmission,
            integerRowReuse = params.integerRowReuse,
            arithmeticLearningWork = params.arithmeticLearningWork,
            arithmeticLearningAllocationBytes = params.arithmeticLearningAllocationBytes,
            costAwarePropagation = params.costAwarePropagation,
        )
    }
}
