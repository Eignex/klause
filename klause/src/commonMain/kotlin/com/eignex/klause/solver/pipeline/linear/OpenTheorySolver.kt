package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.closeOpenBounds
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenBranching
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.SourceWitnessAssembler
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.bindOpenTheoryWork
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.backendName
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.EmaSearchRestart
import com.eignex.klause.solver.search.HeuristicBooleanBranching
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchSelection
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchClauseExchange
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchRestart
import com.eignex.klause.solver.search.SearchRun
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.solver.search.Vsids
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.stats.hasActivity
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import kotlin.time.TimeSource

/**
 * Executes the complete theory route selected for a prepared open source model and answers one uniform
 * [OpenTheoryResult].
 */
internal class OpenTheoryEngine(
    // The route the caller's source model declared, which is all there is to name a backend by when
    // preparation refutes the model before a plan exists.
    private val declaredRoute: ProblemPipeline,
    // Preparation is a phase of the solve, so it runs inside it under the caller's stop rather than
    // ahead of it. Its result is kept: selecting the plan reads every factor and builds the theory
    // fragment, which on a large model is most of what a short budget has, so several feasibility
    // rounds through one engine pay for it once.
    private val prepareSource: (ExecutionControl) -> OpenSourcePreparation,
    private val preparationCancellation: ExecutionControl,
    private val reuseOpeningBoundAttempt: Boolean,
    private val sourceSemantics: EffectiveSourceSemantics,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
) {
    private var preparation: OpenSourcePreparation? = null
    private var closedBounds: OpenPresolveResult? = null
    private var closedLpStats: LpStats = LpStats()

    /**
     * Decide [model], preparing its source as the solve's first phase.
     *
     * [route] is the route the source model declares; the one the theory runs on is selected again from
     * what preparation produced, which is the only route that can be indexed by the factors it left.
     */
    constructor(model: Problem, route: ProblemPipeline) : this(
        model,
        route,
        PresolveConfig.DEFAULT,
        false,
        ExecutionControl.Never,
        null,
    )

    internal constructor(
        model: Problem,
        route: ProblemPipeline,
        presolveConfig: PresolveConfig,
        solutionSetSensitive: Boolean,
        presolveCancellation: ExecutionControl,
        presolveBudget: PresolveBudget?,
        projections: PreparedFactorProjections? = null,
        capturedPlan: ComponentPlan? = null,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ) : this(
        route,
        { cancellation ->
            model.prepareOpenSource(
                config = presolveConfig,
                solutionSetSensitive = solutionSetSensitive,
                cancellation = cancellation,
                budget = presolveBudget,
                projections = projections,
                presolveCancellation = presolveCancellation.withAccounting(cancellation).includingStop( cancellation),
                capturedPlan = capturedPlan,
            )
        },
        presolveCancellation,
        false,
        model.semantics,
        lpTuning,
    )

    internal constructor(
        planned: OpenSourcePreparation.Planned,
        preparationCancellation: ExecutionControl,
        reuseOpeningBoundAttempt: Boolean,
        declaredRoute: ProblemPipeline = planned.route,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ) : this(declaredRoute, { planned }, preparationCancellation, reuseOpeningBoundAttempt,
        planned.prepared.source.semantics, lpTuning)

    init {
        require(declaredRoute != ProblemPipeline.FINITE_CP && declaredRoute != ProblemPipeline.UNSUPPORTED_OPEN) {
            "open theory solver requires a supported open source model"
        }
    }

    /** Decides the model through its component plan. */
    fun solve(params: TheoryParams = TheoryParams()): OpenTheoryResult = solve(
        params,
        OpenTheorySolveState(params),
    )

    // One feasibility round against the caller's solve-wide `state`.
    internal fun solve(params: TheoryParams, state: OpenTheorySolveState): OpenTheoryResult {
        val result = solvePrepared(params, state)
        val stats = result.stats.copy(smt = state.smt.snapshot())
        return when (result) {
            is OpenTheoryResult.Sat -> result.copy(stats = stats)
            is OpenTheoryResult.Unsat -> result.copy(stats = stats)
            is OpenTheoryResult.Unknown -> result.copy(stats = stats)
        }.withSourceSemantics(sourceSemantics)
    }

    private fun solvePrepared(params: TheoryParams, state: OpenTheorySolveState): OpenTheoryResult =
        when (val begun = begin(params, state, SearchNodePolicy.ExpandAll)) {
            is OpenTheoryStart.Decided -> begun.result

            is OpenTheoryStart.Running -> begun.run.use {
                checkNotNull(
                    it.advance(),
                ) { "an unsliced run never pauses" }
            }
        }

    // Stops at the first branch: decided when preparation or the root settles the model, else a run
    // `OpenTheoryRun.advance` drives. `nodePolicy` sees every branch, so a caller that pauses there gets a
    // resumable run; the theory's own checks stop only on `params`' tokens, never on a slice.
    @Suppress("TooGenericExceptionCaught") // Invocation cleanup preserves an arbitrary primary failure.
    internal fun begin(
        params: TheoryParams,
        state: OpenTheorySolveState,
        nodePolicy: SearchNodePolicy,
        automaticRealLinearScheduling: Boolean = false,
        clauseExchange: SearchClauseExchange? = null,
    ): OpenTheoryStart {
        val work = state.work
        val cancellation = params.timeout.withAccounting(params.cancellation).includingStop( params.cancellation)
        val stats = SolveStatsSink(backend = declaredRoute.backendName())
        stats.start()
        // Preparation reads the whole model, so a budget already spent is answered before that work
        // starts rather than after it.
        if (cancellation()) return OpenTheoryStart.Decided(unknown(params.timeout(), stats = stats, state = state))
        // Preparation runs before the route exists, so its refutation is the model's verdict.
        val source = prepare(cancellation)
        val prepared = source.prepared
        stats.presolve = prepared.stats
        if (cancellation()) return OpenTheoryStart.Decided(unknown(params.timeout(), stats = stats, state = state))
        val routed = when (source) {
            is OpenSourcePreparation.Refuted -> return OpenTheoryStart.Decided(
                OpenTheoryResult.Unsat(stats.finish(state)),
            )

            is OpenSourcePreparation.Planned -> source
        }
        val selectedPlan = routed.plan
        if (selectedPlan.encodingDecline == EncoderDecline.RESOURCE) {
            return OpenTheoryStart.Decided(unknown(false, budgetExhausted = true, stats = stats, state = state))
        }
        val route = routed.route
        stats.backend = route.backendName()
        // Close the open sides before the theory sees them. A proved bound narrows the box the theory
        // searches; a refutation here is over the genuinely open ranges, so it refutes the unbounded model
        // rather than an invented box, and is reportable as unsat.
        val model = if (reuseOpeningBoundAttempt) {
            routed.model
        } else {
            val closed = closedBounds ?: run {
                val boundStop = boundCancellation(prepared, cancellation)
                val boundLp = LpStatsSink(LpRoute.STANDALONE)
                val mark = TimeSource.Monotonic.markNow()
                val result = try {
                    routed.model.closeOpenBounds(boundStop, boundLp, lpTuning = lpTuning)
                } finally {
                    prepared.elapsed += mark.elapsedNow()
                }
                val snapshot = boundLp.snapshot()
                if (snapshot.hasActivity()) closedLpStats = closedLpStats.mergedWith(snapshot)
                if (!boundStop()) closedBounds = result
                result
            }
            if (closedLpStats.hasActivity()) {
                val base = prepared.stats
                stats.presolve = base.copy(lpStats = base.lpStats.mergedWith(closedLpStats))
            } else {
                stats.presolve = prepared.stats
            }
            when (closed) {
                OpenPresolveResult.Refuted -> return OpenTheoryStart.Decided(
                    OpenTheoryResult.Unsat(stats.finish(state)),
                )

                is OpenPresolveResult.Tightened -> closed.spec
            }
        }
        val plan = selectedPlan.forObjectiveRound(model, appended = false, cancellation = cancellation)
        if (cancellation()) return OpenTheoryStart.Decided(unknown(params.timeout(), stats = stats, state = state))
        val cpDomains = plan.cpSourceDomains(model)
        val planned = plan.search(
            model,
            cpDomains,
            maxChecks = params.maxLeaves,
            cancellation = cancellation,
            learnedDb = SearchLearnedDbParams(params.maxLearnedClauses, params.lbdGlue),
            smtStats = state.smt,
            theorySolveStop = cancellation,
        )
        var handedOff = false
        var failure: Throwable? = null
        try {
            val automaticRealLinear = automaticRealLinearScheduling && plan.theoryPipeline == ProblemPipeline.EXACT_LRA
            (planned.theory as? ExactLiraSearchComponent)?.let {
                if (lpTuning != LpTuning.DEFAULT) {
                    it.solveWith(LpSolveContext.Production.copy(tuning = lpTuning.engine), lpTuning)
                }
                it.observePrimaryLpWith(stats.lp.certificationObserver(LpRoute.STANDALONE))
                it.observeCompleteTraversal()
                it.useMixedPointCompletion()
                it.useIncrementalLinearPropagation()
                it.useTableauGmi()
                if (automaticRealLinear) {
                    it.deferAlternatePartialNumericalChecks()
                    it.useSourcePolarityForOpeningPoint()
                    it.useViolatedLogicalCrashAtOpening()
                }
            }
            planned.session.bindOpenTheoryWork(work)
            if (clauseExchange != null && prepared.preservesSourceBooleans(cancellation)) {
                planned.session.attachClauseExchange(clauseExchange)
            }
            when (planned.session.initialize()) {
                ComponentResult.Consistent -> Unit

                is ComponentResult.Conflict -> return OpenTheoryStart.Decided(
                    OpenTheoryResult.Unsat(stats.finish(state)),
                )

                ComponentResult.Indeterminate -> return OpenTheoryStart.Decided(
                    unknown(
                        params.timeout(),
                        planned.session.checkBudgetExhausted(),
                        stats,
                        state,
                        cause = planned.session.executionControls.stopCause,
                    ),
                )
            }
            val selectedBranching = when (params.openBranching) {
                OpenBranching.Automatic -> if (
                    (automaticRealLinear ||
                        (plan.theoryPipeline == ProblemPipeline.EXACT_LIRA &&
                            (planned.theory as? ExactLiraSearchComponent)?.defaultMixedPointOwner == true)) &&
                    model.numBoolVars > 0
                ) {
                    OpenBranching.Activity
                } else {
                    OpenBranching.SourceOrder
                }
                else -> params.openBranching
            }
            val branching = when (selectedBranching) {
                OpenBranching.Activity -> HeuristicBooleanBranching(Vsids(), model.numBoolVars)
                OpenBranching.SourceOrder, OpenBranching.Automatic -> BooleanBranching.SourceOrder(model.numBoolVars)
            }
            val solveParams = SearchSolveParams(
                maxDecisions = state.remainingDecisions(),
                restart = params.sharedRestart?.let(SearchRestart::Every)
                    ?: if (selectedBranching == OpenBranching.Activity && model.numBoolVars > 0) {
                        EmaSearchRestart()
                    } else {
                        SearchRestart.Never
                    },
            )
            val run = planned.session.openRun(
                model.numBoolVars,
                solveParams,
                decisionBudget = state.decisionBudget,
                booleanBranching = branching,
                observer = branching as? SearchRunObserver ?: SearchRunObserver.None,
                nodePolicy = nodePolicy,
                candidateHints = observedCandidateHints(
                    SearchCandidateHints.None,
                    planned.candidateHints,
                    state.smt.hintUsage,
                ),
                branchSelection = if ((planned.theory as? ExactLiraSearchComponent)
                        ?.prefersRelativeIntegerBranches == true
                ) {
                    SearchBranchSelection.Priority(listOf(SearchBranchKind.Arithmetic, SearchBranchKind.Boolean,
                        SearchBranchKind.Finite))
                } else if (plan.theoryPipeline == ProblemPipeline.EXACT_LIRA &&
                    plan.cpIntVars.isNotEmpty()
                ) SearchBranchSelection.Priority(listOf(SearchBranchKind.Boolean, SearchBranchKind.Arithmetic,
                    SearchBranchKind.Finite)) else SearchBranchSelection.Default,
            )
            handedOff = true
            return OpenTheoryStart.Running(OpenTheoryRun(planned, run, prepared, stats, state, params))
        } catch (primary: Throwable) {
            failure = primary
            throw primary
        } finally {
            if (!handedOff) planned.closeAfter(failure)
        }
    }

    // Closing it releases the search.
    internal inner class OpenTheoryRun(
        private val planned: PlannedSearch,
        private val run: SearchRun,
        private val prepared: PreparedSource,
        private val stats: SolveStatsSink,
        private val state: OpenTheorySolveState,
        private val params: TheoryParams,
    ) : AutoCloseable {
        private val witnesses = SourceWitnessAssembler(prepared.mapping.target, prepared.source)

        val preparationStats: PresolveStats? get() = stats.presolve

        val session: com.eignex.klause.solver.search.SearchSession get() = planned.session

        // Null when the node policy paused the search.
        fun advance(): OpenTheoryResult? = when (val event = run.next()) {
            is SearchRunEvent.Satisfied -> {
                val assignment = witnesses.assemble(event.model, prepared.mapping)
                if (assignment != null) {
                    OpenTheoryResult.Sat(assignment, stats.finish(state, planned.session))
                } else if (params.timeout() || params.cancellation() || state.work.exhausted) {
                    unknown(params.timeout(), stats = stats, state = state, session = planned.session)
                } else {
                    OpenTheoryResult.Unknown(TerminationReason.Unsupported, stats.finish(state, planned.session))
                }
            }

            SearchRunEvent.Exhausted -> OpenTheoryResult.Unsat(stats.finish(state, planned.session))

            SearchRunEvent.Paused -> null

            is SearchRunEvent.Indeterminate -> unknown(
                params.timeout(),
                planned.session.checkBudgetExhausted() || planned.session.decisionBudgetExhausted(),
                stats,
                state,
                planned.session,
                planned.session.executionControls.stopCause,
            )
        }

        override fun close() = planned.close()
    }

    private fun PreparedSource.preservesSourceBooleans(cancellation: ExecutionControl): Boolean {
        if (mapping.source === mapping.target) return true
        val remap = mapping.retainedCoordinates(cancellation) ?: return false
        if (remap.boolCount != source.numBoolVars) return false
        for (b in 0 until remap.boolCount) {
            if (remap.bool(b) != b) return false
        }
        return true
    }

    private fun prepare(cancellation: ExecutionControl): OpenSourcePreparation = preparation
        ?: prepareSource(cancellation).also {
            if (!cancellation() &&
                (it as? OpenSourcePreparation.Planned)?.plan?.encodingDecline != EncoderDecline.RESOURCE
            ) preparation = it
        }

    // What is left of preparation's allowance, capped by the solve's own.
    private fun boundCancellation(prepared: PreparedSource, cancellation: ExecutionControl): ExecutionControl =
        alsoStoppedBy(cancellation).let { stop -> prepared.budget?.orSpent(stop) ?: stop }

    private fun alsoStoppedBy(cancellation: ExecutionControl): ExecutionControl =
        preparationCancellation.includingStop( cancellation)

    private fun unknown(
        timedOut: Boolean,
        budgetExhausted: Boolean = false,
        stats: SolveStatsSink,
        state: OpenTheorySolveState,
        session: com.eignex.klause.solver.search.SearchSession? = null,
        cause: SearchStopCause? = null,
    ): OpenTheoryResult.Unknown {
        stats.timedOut = timedOut || cause == SearchStopCause.Timeout
        return OpenTheoryResult.Unknown(
            when {
                timedOut || cause == SearchStopCause.Timeout -> TerminationReason.Timeout

                budgetExhausted || state.work.exhausted || cause == SearchStopCause.WorkAllowance ||
                    cause == SearchStopCause.CheckAllowance || cause == SearchStopCause.DecisionAllowance ||
                    cause == SearchStopCause.OperationAllowance -> TerminationReason.BudgetExhausted

                cause == SearchStopCause.Cancelled -> TerminationReason.Cancelled
                cause == SearchStopCause.RepresentationDecline -> TerminationReason.RepresentationDeclined

                else -> TerminationReason.Cancelled
            },
            stats.finish(state, session),
        )
    }

    private fun SolveStatsSink.finish(
        state: OpenTheorySolveState,
        session: com.eignex.klause.solver.search.SearchSession? = null,
    ): SolveStats {
        state.capture(session)
        openTheory = state.work.snapshot()
        smt = state.smt.snapshot()
        openTheoryClauses = state.clauses
        openHints = state.hints
        stop()
        return snapshot().let { it.copy(search = it.search.mergedWith(state.progress(null))) }
    }
}

// How `OpenTheoryEngine.begin` left a solve: decided before the first branch, or running.
internal sealed interface OpenTheoryStart {
    // Preparation, bound closing or the root settled the model.
    class Decided(val result: OpenTheoryResult) : OpenTheoryStart

    class Running(val run: OpenTheoryEngine.OpenTheoryRun) : OpenTheoryStart
}
