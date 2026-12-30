package com.eignex.klause.solver.search

/**
 * Resumable traversal of a [SearchSession].
 *
 * Frames contain public shared decisions only, so CP and integer-theory splits share the same
 * push, propagation, retraction, restart and budget path.
 */
class SearchRun internal constructor(
    private val session: SearchSession,
    private val params: SearchSolveParams,
    private val booleanBranching: BooleanBranching,
    private val decisionBudget: SearchDecisionBudget,
    private val observer: SearchRunObserver,
    private val modelContinuation: SearchModelContinuation,
    private val modelPolicy: SearchModelPolicy,
    private val nodePolicy: SearchNodePolicy,
    private val lifecycle: SearchRunLifecycle,
    private val branchSelection: SearchBranchSelection,
    private var minimumDecisionLevel: Int,
    private val retryLeaves: Boolean = true,
) {
    private val branchObserver = observer as? SearchBranchAttemptObserver
    private val branchSources = if (branchSelection === SearchBranchSelection.Default) {
        null
    } else {
        object : SearchBranchSources {
            override fun booleanAlternatives(): List<SearchDecision>? =
                booleanBranching.alternatives(session) ?: session.unassignedLemmaBranch()
            override fun componentAlternatives(kind: SearchBranchKind?): List<SearchDecision>? =
                session.branchAlternatives(kind)
        }
    }
    private val frontier = TrailedFrontier(session)
    private var queryRoot = minimumDecisionLevel
    private var decisions = 0L
    private var decisionsSinceRestart = 0L
    private var sawIndeterminate = false
    private var indeterminateCause: SearchStopCause? = null

    // Whether the last `applyLearnedConflict` call reached its backjump, so the conflict that produced it is spent.
    private var learnedApplied = false
    private var resumeAfterSolution = false
    private var lastModel: AssembledSearchModel? = null
    private var pendingModel: AssembledSearchModel? = null
    internal var excludeModelAtRoot: ((AssembledSearchModel) -> SearchRunDisposition?)? = null

    // The level the run never backtracks below: 0, or the conditioned root a scoped run was reset at.
    internal val rootLevel: Int get() = minimumDecisionLevel

    // Failures that reach the traversal as a prune without a reason, or as a conflict no component resolves into a
    // learned consequence; each steps back chronologically. Spans resets, like the session's learning counters.
    internal var failuresWithoutReason = 0L
        private set

    // A zero count is omitted, as in the session's conflict accounting.
    internal fun learningAccounting(): Map<String, Long> =
        if (failuresWithoutReason == 0L) emptyMap() else mapOf("learningFailuresWithoutReason" to failuresWithoutReason)
    private var terminal: SearchRunEvent? = null
    internal var recordComponentStops = false
    internal var componentStop: SearchComponentStop? = null
        private set
    internal var componentStopReplayed = false
        private set
    private var started = false
    private var rootPropagated = false
    private var budgetInterrupted = false
    private val cancellationPoller = SearchCancellationPoller()
    internal var pauseBeforeDecision: () -> Boolean = { false }
    internal var restartBeforeBranch: () -> Boolean = { false }
    internal var onChargedDecision: ((SearchDecision) -> Unit)? = null
    private var pendingAdvance = false
    private var surfaceSkip = false
    private var pendingCancellation = false
    private var pendingCheck = false
    private var pendingLeafConflict: SearchExplanation? = null
    private var retryingAssertion = false
    private var pendingLearnedPropagation: SearchPendingLearnedPropagation? = null
    internal val learnedPropagationPending: Boolean
        get() = pendingLearnedPropagation != null || leafRetries?.propagationPending == true
    private var leafRetries: SearchLeafRetries? = null
    private var retryingLeaves = false
    private var coverageComplete = false
    private var unresolvedModel = false
    private var pendingRetryBlock: AssembledSearchModel? = null
    private var pendingModelBlockPropagation = false
    internal val hasUnresolvedModels: Boolean get() = unresolvedModel || leafRetries?.unresolvedModels == true

    /** Poll on a fixed cadence so a node budget always pauses at the same node. */
    var fixedCancellationCadence: Boolean
        get() = cancellationPoller.fixedCadence
        set(value) {
            cancellationPoller.fixedCadence = value
        }

    init {
        session.queryRootLevel = queryRoot
        params.restart.beginRun()
    }

    /** Advance until the next model or terminal verdict. */
    fun next(): SearchRunEvent {
        if (!retryingLeaves) {
            val event = advance()
            if (!coverageComplete || leafRetries?.pending != true) return event
            terminal = null
            retryingLeaves = true
        }
        while (true) {
            terminal?.let {
                if (recordComponentStops && it == SearchRunEvent.Indeterminate.Component) componentStopReplayed = true
                return it
            }
            pendingRetryBlock?.let { model -> blockRetryModel(model)?.let { return it } }
            when (val event = checkNotNull(leafRetries).next()) {
                is SearchRunEvent.Satisfied -> return event
                SearchRunEvent.Paused -> if (pendingRetryBlock == null) return event
                SearchRunEvent.Exhausted -> return finish(exhausted())
                SearchRunEvent.Indeterminate.Component -> {
                    rememberIndeterminate()
                    return finish(SearchRunEvent.Indeterminate.Component)
                }
                SearchRunEvent.Indeterminate.Budget, SearchRunEvent.Indeterminate.Cancelled -> return finish(event)
            }
        }
    }

    private fun blockRetryModel(model: AssembledSearchModel): SearchRunEvent? {
        stopBeforeModelBlock()?.let { return it }
        pendingRetryBlock = null
        return excludeConsumedModelAtRoot(
            model,
            onConsistent = { checkNotNull(leafRetries).restartSelected() },
            onPause = { pendingRetryBlock = model },
        ) {
            finish(exhausted())
        }
    }

    private fun excludeConsumedModelAtRoot(
        model: AssembledSearchModel,
        onConsistent: () -> Unit,
        onPause: () -> Unit,
        onConflict: () -> SearchRunEvent,
    ): SearchRunEvent? {
        if (!pendingModelBlockPropagation) {
            val custom = excludeModelAtRoot
            if (custom != null) {
                session.popTo(0)
                val disposition = custom(model)
                if (disposition != null) {
                    if (disposition == SearchRunDisposition.Continue) onConsistent()
                    else if (disposition == SearchRunDisposition.Pause) onPause()
                    return disposition.toEvent(SearchComponentStop.Site.ModelBlocked)
                }
            }
            when (session.recordModelBlockAtRoot(model)) {
                ComponentResult.Consistent -> pendingModelBlockPropagation = true
                is ComponentResult.Conflict -> return onConflict()
                ComponentResult.Indeterminate -> return handleModelBlockIndeterminate(onPause)
            }
        }
        return when (session.propagate()) {
            ComponentResult.Consistent -> {
                pendingModelBlockPropagation = false
                onConsistent()
                lifecycle.onModelBlocked(session).toEvent(SearchComponentStop.Site.ModelBlocked)
            }
            is ComponentResult.Conflict -> {
                pendingModelBlockPropagation = false
                onConflict()
            }
            ComponentResult.Indeterminate -> handleModelBlockIndeterminate(onPause)
        }
    }

    private fun handleModelBlockIndeterminate(onPause: () -> Unit): SearchRunEvent {
        if (session.cancelled()) {
            val disposition = lifecycle.onCancellation(session)
            if (disposition == SearchRunDisposition.Pause) {
                onPause()
                return SearchRunEvent.Paused
            }
            pendingModelBlockPropagation = false
            if (retryingLeaves && leafRetries?.pending == true) rememberIndeterminate()
            return disposition.toEvent(SearchComponentStop.Site.ModelBlock)
                ?: finish(SearchRunEvent.Indeterminate.Cancelled)
        }
        pendingModelBlockPropagation = false
        return finish(SearchRunEvent.Indeterminate.Component, SearchComponentStop.Site.ModelBlock)
    }

    private fun retryModelPolicy(): SearchModelPolicy = object : SearchModelPolicy {
        override fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition {
            val disposition = modelPolicy.onModel(model, context)
            if (modelContinuation != SearchModelContinuation.BlockAtRoot ||
                (disposition != SearchModelDisposition.Surface && disposition != SearchModelDisposition.Continue)
            ) return disposition
            pendingRetryBlock = model
            return if (disposition == SearchModelDisposition.Surface) disposition else SearchModelDisposition.Pause
        }
    }

    private fun retainLeaf(model: Boolean = false) {
        if (!retryLeaves) {
            unresolvedModel = unresolvedModel || model
            rememberIndeterminate()
            return
        }
        val retries = leafRetries ?: SearchLeafRetries(
            session, { queryRoot }, { decisions < params.maxDecisions },
            committed = { decision ->
                if (!session.executionControls.recordDecision(decision)) {
                    false
                } else {
                    decisions++
                    observer.onCommit(decision, session.decisionLevel)
                    consumeDecision(decision)
                }
            },
            pause = { pauseBeforeDecision() },
            cancelled = {
                val disposition = lifecycle.onCancellation(session)
                if (disposition != SearchRunDisposition.Pause) rememberIndeterminate()
                cancelledEvent(disposition)
            },
            observer = observer,
            openRun = {
                SearchRun(session, params.copy(maxDecisions = (params.maxDecisions - decisions).coerceAtLeast(0L)),
                    booleanBranching, decisionBudget,
                    object : SearchBranchAttemptObserver, SearchRunObserver by observer {
                        override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                            branchObserver?.onAttempt(decision, context)
                        }

                        override fun onAttemptBoolean(literal: Int, context: SearchContext) {
                            branchObserver?.onAttemptBoolean(literal, context)
                        }

                        override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                            decisions++
                            observer.onCommit(decision, decisionLevel)
                        }

                        override fun onCommitBoolean(literal: Int, decisionLevel: Int) {
                            decisions++
                            observer.onCommitBoolean(literal, decisionLevel)
                        }
                    },
                    SearchModelContinuation.Chronological, retryModelPolicy(), nodePolicy,
                    object : SearchRunLifecycle by lifecycle {
                        override fun onStart(context: SearchContext): SearchRunDisposition =
                            SearchRunDisposition.Continue
                    },
                    branchSelection, session.decisionLevel, retryLeaves = false).also {
                    it.pauseBeforeDecision = { pauseBeforeDecision() }
                    it.fixedCancellationCadence = fixedCancellationCadence
                    it.onChargedDecision = onChargedDecision
                }
            },
        ).also { leafRetries = it }
        if (!retries.retain()) {
            unresolvedModel = unresolvedModel || model
            rememberIndeterminate()
        }
    }

    private fun advance(): SearchRunEvent {
        terminal?.let {
            if (recordComponentStops && it == SearchRunEvent.Indeterminate.Component) componentStopReplayed = true
            return it
        }
        if (!started) {
            started = true
            lifecycle.onStart(session).toEvent(SearchComponentStop.Site.Start)?.let { return it }
        }
        if (session.isRootRefuted) return finish(SearchRunEvent.Exhausted)
        if (!rootPropagated) {
            if (session.hasPendingPropagation) {
                when (val result = session.propagate()) {
                    ComponentResult.Consistent -> Unit
                    is ComponentResult.Conflict -> {
                        if (session.decisionLevel == queryRoot) session.recordQueryRootConflict(result.explanation)
                        return finish(SearchRunEvent.Exhausted)
                    }
                    ComponentResult.Indeterminate -> return if (session.cancelled()) {
                        cancelledEvent()
                    } else {
                        finish(SearchRunEvent.Indeterminate.Component, SearchComponentStop.Site.Start)
                    }
                }
            }
            rootPropagated = true
        }
        pendingLearnedPropagation?.let { pending ->
            if (session.cancelled()) return pauseLearnedPropagation()
            when (pending.continuePropagation(session)) {
                ComponentResult.Consistent -> pendingLearnedPropagation = null

                is ComponentResult.Conflict -> {
                    pendingLearnedPropagation = null
                    if (!backtrack()) return stopAfterBacktrack()
                }

                ComponentResult.Indeterminate -> return pauseLearnedPropagation()
            }
        }
        if (!pendingCheck && pendingLeafConflict == null) {
            lifecycle.onResume(session).toEvent(SearchComponentStop.Site.Resume)?.let { return it }
        }
        if (retryingAssertion) {
            if (session.cancelled()) return cancelledAssertion()
            retryingAssertion = false
        }
        pendingModel?.let { model ->
            if (session.cancelled()) {
                return cancelledEvent()
            }
            cancellationPoller.rearm()
            completeModel(model)?.let { return it }
        }
        if (pendingAdvance) {
            pendingAdvance = false
            if (!backtrack()) return stopAfterBacktrack()
        }
        if (resumeAfterSolution) continueAfterModel()?.let { return it }
        return checkNotNull(traversal.drive())
    }

    private val traversal = TrailedSearch()

    private inner class TrailedSearch : SearchEngine<SearchRunEvent>() {
        private var branches: List<SearchDecision> = emptyList()
        private var branchLiteral: Int = -1

        override fun admit(): SearchStep {
            val pollDue = cancellationPoller.due()
            if (session.consumeCancellationPollRequest() || pollDue) {
                if (session.cancelled()) return cancelled()
                cancellationPoller.rearm()
            }
            return SearchStep.Select
        }

        private fun cancelled(): SearchStep = emit(cancelledEvent())

        override fun evaluate(): SearchStep {
            if (pendingCheck) return checkLeaf()
            pendingLeafConflict?.let { pending ->
                pendingLeafConflict = null
                return conflict(pending)
            }
            if (session.decisionLevel > queryRoot && restartBeforeBranch()) return SearchStep.Restart
            when (val node = nodePolicy.beforeBranch(session)) {
                SearchNodeDisposition.Expand -> Unit
                SearchNodeDisposition.Prune -> {
                    observer.onConflict(null)
                    failuresWithoutReason++
                    return SearchStep.Refuted
                }
                is SearchNodeDisposition.Backjump -> return backjump(node)
                SearchNodeDisposition.Indeterminate -> return emit(
                    finish(SearchRunEvent.Indeterminate.Component, SearchComponentStop.Site.NodePolicy),
                )
                SearchNodeDisposition.Pause -> return SearchStep.Pause
            }
            return selectBranch()
        }

        private fun selectBranch(): SearchStep {
            val sources = branchSources
            if (sources != null) {
                val choices = branchSelection.alternatives(sources) ?: return checkLeaf()
                return prepareListSplit(choices)
            }
            val heuristicLiteral = booleanBranching.nextBooleanLiteralOrFallback(session)
            if (heuristicLiteral >= 0) return prepareBoolSplit(heuristicLiteral)
            if (heuristicLiteral == FALLBACK_BOOLEAN_SPLIT) {
                booleanBranching.alternatives(session)?.let { return prepareListSplit(it) }
            }
            val lemmaLiteral = session.unassignedLemmaLiteral()
            if (lemmaLiteral >= 0) {
                session.theoryAlternativesForLiteral(lemmaLiteral)?.let { return prepareListSplit(it) }
                return prepareBoolSplit(lemmaLiteral)
            }
            val choices = session.branchAlternatives() ?: return checkLeaf()
            return prepareListSplit(choices)
        }

        private fun prepareBoolSplit(literal: Int): SearchStep {
            if (session.consumeCancellationPollRequest() && session.cancelled()) return cancelled()
            if (restartDue()) return SearchStep.Restart
            branchLiteral = literal
            return SearchStep.Split
        }

        private fun prepareListSplit(choices: List<SearchDecision>): SearchStep {
            if (session.consumeCancellationPollRequest() && session.cancelled()) return cancelled()
            if (choices.isEmpty()) return SearchStep.Refuted
            if (restartDue()) return SearchStep.Restart
            if (choices is BooleanAlternatives) {
                branchLiteral = choices.preferred
                return SearchStep.Split
            }
            branchLiteral = -1
            branches = choices
            return SearchStep.Split
        }

        private fun backjump(node: SearchNodeDisposition.Backjump): SearchStep {
            observer.onConflict(null)
            observer.onLearnedNodeBackjump()
            return when (applyLearnedConflict(node.consequence, retainPropagation = true)) {
                SearchLearnedConflictResult.Resume -> SearchStep.Next
                SearchLearnedConflictResult.Exhausted -> emit(finish(SearchRunEvent.Exhausted))
                SearchLearnedConflictResult.Chronological -> SearchStep.Refuted
                SearchLearnedConflictResult.Indeterminate -> emit(
                    if (learnedPropagationPending) pauseLearnedPropagation()
                    else finish(SearchRunEvent.Indeterminate.Component, SearchComponentStop.Site.LearnedConflict),
                )
                is SearchLearnedConflictResult.Backjump -> error("learned conflict cascade did not terminate")
            }
        }

        private fun checkLeaf(): SearchStep {
            val leaf = session.checkForRun()
            if (leaf === SearchSession.LeafCheckResult.Rebranch) {
                pendingCheck = false
                return SearchStep.Next
            }
            val result = (leaf as SearchSession.LeafCheckResult.Check).result
            pendingCheck = result == ComponentCheck.Paused
            return when (result) {
                ComponentCheck.Paused -> SearchStep.Pause
                ComponentCheck.Feasible -> SearchStep.Candidate
                ComponentCheck.Indeterminate -> SearchStep.Unresolved
                is ComponentCheck.Infeasible -> conflict(result.explanation)
            }
        }

        private fun conflict(explanation: SearchExplanation?): SearchStep {
            val resolution = if (session.hasNativeConflictResolver) null else session.explainedConflict(explanation)
            if (resolution == null && session.consumeCancellationPollRequest() && session.cancelled()) {
                pendingLeafConflict = explanation
                return cancelled()
            }
            observer.onConflict(null)
            if (session.decisionLevel == queryRoot) session.recordQueryRootConflict(explanation)
            when (applyExplainedResolution(resolution)) {
                LearnedOutcome.RESUMED -> return if (restartDue()) SearchStep.Restart else SearchStep.Next
                LearnedOutcome.ABANDONED -> return SearchStep.Refuted
                LearnedOutcome.UNAPPLIED -> retainExplanation(explanation)
            }
            if (restartDue()) return SearchStep.Restart
            return if (resolveConflict()) SearchStep.Next else SearchStep.Refuted
        }

        override fun accept(): SearchStep {
            params.restart.onSolution()
            val model = session.model()
            lastModel = model
            observer.onModel(model)
            return completeModel(model)?.let(::emit) ?: SearchStep.Next
        }

        override fun split(): SearchStep {
            val literal = branchLiteral
            if (literal >= 0) {
                branchLiteral = -1
                frontier.splitBool(literal)
            } else {
                frontier.split(branches)
                branches = emptyList()
            }
            return when (advanceFrontier(fresh = true)) {
                TrailAdvance.Expanded -> SearchStep.Next
                TrailAdvance.Paused -> SearchStep.Pause
                TrailAdvance.Cancelled -> emit(cancelledAssertion())
                TrailAdvance.Budget -> emit(finish(SearchRunEvent.Indeterminate.Budget))
                TrailAdvance.Exhausted -> SearchStep.Refuted
            }
        }

        override fun unresolved(): SearchStep {
            val disposition = if (session.cancelled()) lifecycle.onCancellation(session) else null
            if (disposition == SearchRunDisposition.Pause) return SearchStep.Pause
            if (disposition != null) {
                rememberIndeterminate()
                return emit(cancelledEvent(disposition))
            }
            retainLeaf()
            return retreat(indeterminate = true)
        }

        override fun refuted(): SearchStep = retreat(indeterminate = false)

        private fun retreat(indeterminate: Boolean): SearchStep = when {
            backtrack() -> SearchStep.Next
            frontier.empty && !pendingCancellation && !pendingAdvance && !budgetInterrupted -> SearchStep.Exhausted
            else -> emit(stopAfterBacktrack(indeterminate))
        }

        private fun restartDue(): Boolean =
            decisionsSinceRestart > 0 && params.restart.shouldRestart(decisionsSinceRestart)

        override fun restart(): SearchStep = this@SearchRun.restart()?.let(::emit) ?: SearchStep.Next

        override fun exhausted(): SearchRunEvent = stopAfterBacktrack()

        override fun pause(): SearchRunEvent = SearchRunEvent.Paused
    }

    internal fun surfaceSkippedModel() {
        surfaceSkip = true
    }

    private fun completeModel(model: AssembledSearchModel): SearchRunEvent? {
        pendingModel = null
        resumeAfterSolution = true
        when (val disposition = modelPolicy.onModel(model, session)) {
            SearchModelDisposition.Pause -> {
                resumeAfterSolution = false
                pendingModel = model
                return SearchRunEvent.Paused
            }

            SearchModelDisposition.Surface -> return SearchRunEvent.Satisfied(model)

            SearchModelDisposition.Indeterminate -> {
                resumeAfterSolution = false
                lastModel = null
                return finish(SearchRunEvent.Indeterminate.Component, SearchComponentStop.Site.ModelPolicy)
            }

            is SearchModelDisposition.Retry -> {
                retainLeaf(model = true)
                resumeAfterSolution = false
                lastModel = null
                if (disposition.surface) {
                    pendingAdvance = true
                    return SearchRunEvent.Satisfied(model)
                }
                skipModel()?.let { return it }
            }

            SearchModelDisposition.Skip -> {
                resumeAfterSolution = false
                lastModel = null
                if (surfaceSkip) {
                    surfaceSkip = false
                    pendingAdvance = true
                    return SearchRunEvent.Satisfied(model)
                }
                skipModel()?.let { return it }
            }

            SearchModelDisposition.Continue -> continueAfterModel()?.let { return it }
        }
        return null
    }

    private fun continueAfterModel(): SearchRunEvent? {
        stopBeforeModelBlock()?.let { return it }
        resumeAfterSolution = false
        return when (modelContinuation) {
            SearchModelContinuation.Chronological -> if (backtrack()) null else stopAfterBacktrack()

            SearchModelContinuation.BlockAtRoot -> excludeConsumedModelAtRoot(
                checkNotNull(lastModel),
                onConsistent = { frontier.clear() },
                onPause = { resumeAfterSolution = true },
                onConflict = { finish(SearchRunEvent.Exhausted) },
            )
        }
    }

    private fun skipModel(): SearchRunEvent? {
        // A complete check can cost more than the nodes between cadence polls.
        if (session.cancelled()) {
            val event = cancelledEvent()
            if (event == SearchRunEvent.Paused) pendingAdvance = true
            return event
        }
        return if (!backtrack()) stopAfterBacktrack() else null
    }

    private fun stopBeforeModelBlock(): SearchRunEvent? {
        if (modelContinuation != SearchModelContinuation.BlockAtRoot || !session.cancelled()) return null
        val disposition = lifecycle.onCancellation(session)
        if (retryingLeaves && leafRetries?.pending == true && disposition != SearchRunDisposition.Pause) {
            rememberIndeterminate()
        }
        return cancelledEvent(disposition)
    }

    private fun advanceFrontier(fresh: Boolean = false): TrailAdvance =
        frontier.advance(fresh, ::beforeDecision, ::enterBooleanDecision, ::enterDecision)

    private fun beforeDecision(): TrailAdvance? {
        if (pauseBeforeDecision()) {
            pendingAdvance = true
            return TrailAdvance.Paused
        }
        if (session.consumeCancellationPollRequest() && session.cancelled()) {
            pendingAdvance = true
            pendingCancellation = true
            return TrailAdvance.Cancelled
        }
        if (decisions == params.maxDecisions) {
            session.markDecisionBudgetExhausted()
            return TrailAdvance.Budget
        }
        return null
    }

    private fun enterBooleanDecision(
        frame: TrailedFrontier.Frame,
        index: Int,
        literal: Int,
        level: Int,
    ): TrailAdvance? {
        // Owed work can decide the alternative and then be interrupted, so the push settles it before any is skipped.
        // Complementary literals cannot both be true, so an earlier completed alternative cannot cover this one.
        if (!session.owesPropagation && session.isFalseLiteral(literal)) return null
        if (!session.executionControls.canCommitDecision()) return TrailAdvance.Budget
        branchObserver?.onAttemptBoolean(literal, session)
        when (val result = session.pushBooleanAlternative(literal)) {
            ComponentResult.Consistent -> {
                if (!session.lastPushCreatedLevel()) return null
                if (!session.executionControls.recordBooleanDecision(literal)) return TrailAdvance.Budget
                decisions++
                decisionsSinceRestart++
                observer.onCommitBoolean(literal, session.decisionLevel)
                if (!consumeBooleanDecision(literal)) {
                    session.markDecisionBudgetExhausted()
                    return TrailAdvance.Budget
                }
                frame.markCompleted(index)
                return TrailAdvance.Expanded
            }

            ComponentResult.Indeterminate -> {
                val interrupted = session.cancelled()
                session.popTo(level)
                if (interrupted) {
                    // Retraction restores the completed parent; the unrefuted alternative must be retried.
                    pendingAdvance = true
                    pendingCancellation = true
                    retryingAssertion = true
                    return TrailAdvance.Cancelled
                }
                rememberIndeterminate()
            }

            is ComponentResult.Conflict -> {
                if (session.consumeCancellationPollRequest() && session.cancelled()) {
                    return cancelAssertion(level)
                }
                val resolution = if (session.hasNativeConflictResolver) {
                    null
                } else {
                    session.explainedConflict(result.explanation)
                }
                if (resolution == null && session.consumeCancellationPollRequest() && session.cancelled()) {
                    return cancelAssertion(level)
                }
                observer.onConflictBoolean(literal)
                val outcome = applyExplainedResolution(resolution)
                if (outcome == LearnedOutcome.RESUMED) return TrailAdvance.Expanded
                if (session.decisionLevel < level) return TrailAdvance.Exhausted
                // Only an unapplied learned conflict leaves the original conflict for chronological resolvers.
                val unapplied = outcome == LearnedOutcome.UNAPPLIED
                if (unapplied) retainExplanation(result.explanation)
                session.popTo(level)
                if (unapplied && resolveConflict()) return TrailAdvance.Expanded
                frame.markCompleted(index)
            }
        }
        return null
    }

    private fun enterDecision(
        frame: TrailedFrontier.Frame,
        index: Int,
        decision: SearchDecision,
        level: Int,
    ): TrailAdvance? {
        // Owed work can decide the alternative and then be interrupted, so the push settles it before any is skipped.
        if (!session.owesPropagation) {
            if (decision.isFalse(session)) return null
            if (decision.isTrue(session) && frame.hasCompletedMatching(index) { it.isTrue(session) }) return null
        }
        if (!session.executionControls.canCommitDecision()) return TrailAdvance.Budget
        branchObserver?.onAttempt(decision, session)
        when (val result = session.pushAlternative(decision)) {
            ComponentResult.Consistent -> {
                if (!session.lastPushCreatedLevel()) return null
                if (!session.executionControls.recordDecision(decision)) return TrailAdvance.Budget
                decisions++
                decisionsSinceRestart++
                observer.onCommit(decision, session.decisionLevel)
                if (!consumeDecision(decision)) {
                    session.markDecisionBudgetExhausted()
                    return TrailAdvance.Budget
                }
                frame.markCompleted(index)
                return TrailAdvance.Expanded
            }

            ComponentResult.Indeterminate -> {
                val interrupted = session.cancelled()
                session.popTo(level)
                if (interrupted) {
                    // Retraction restores the completed parent; the unrefuted alternative must be retried.
                    pendingAdvance = true
                    pendingCancellation = true
                    retryingAssertion = true
                    return TrailAdvance.Cancelled
                }
                rememberIndeterminate()
            }

            is ComponentResult.Conflict -> {
                if (session.consumeCancellationPollRequest() && session.cancelled()) {
                    // Conflict analysis was cut by cancellation: retract and retry on the next slice so learning
                    // is preserved instead of falling back chronologically.
                    return cancelAssertion(level)
                }
                val resolution = if (session.hasNativeConflictResolver) {
                    null
                } else {
                    session.explainedConflict(result.explanation)
                }
                if (resolution == null && session.consumeCancellationPollRequest() && session.cancelled()) {
                    return cancelAssertion(level)
                }
                observer.onConflict(decision)
                val outcome = applyExplainedResolution(resolution)
                if (outcome == LearnedOutcome.RESUMED) return TrailAdvance.Expanded
                if (session.decisionLevel < level) return TrailAdvance.Exhausted
                // Only an unapplied learned conflict leaves the original conflict for chronological resolvers.
                val unapplied = outcome == LearnedOutcome.UNAPPLIED
                if (unapplied) retainExplanation(result.explanation)
                session.popTo(level)
                if (unapplied && resolveConflict()) return TrailAdvance.Expanded
                frame.markCompleted(index)
            }
        }
        return null
    }

    private fun cancelAssertion(level: Int): TrailAdvance {
        session.popTo(level)
        pendingAdvance = true
        pendingCancellation = true
        retryingAssertion = true
        return TrailAdvance.Cancelled
    }

    private fun SearchDecision.isFalse(context: SearchContext): Boolean = when (this) {
        is SearchDecision.Bool -> context.boolValue(literal ushr 1) == (literal and 1 != 0)

        is SearchDecision.IntAtMost -> (context.intLowerBound(variable) ?: Long.MIN_VALUE) > upper

        is SearchDecision.IntAtLeast -> (context.intUpperBound(variable) ?: Long.MAX_VALUE) < lower

        is SearchDecision.IntEqual -> {
            val lo = context.intLowerBound(variable)
            val hi = context.intUpperBound(variable)
            (lo != null && value < lo) || (hi != null && value > hi)
        }

        is SearchDecision.Theory -> {
            val literal = if (decision is RegisteredTheoryDecision) context.atomLiteral(this) else null
            literal != null && context.boolValue(literal ushr 1) == (literal and 1 != 0)
        }
    }

    private fun SearchDecision.isTrue(context: SearchContext): Boolean = when (this) {
        is SearchDecision.Bool -> context.boolValue(literal ushr 1) == (literal and 1 == 0)

        is SearchDecision.IntAtMost -> (context.intUpperBound(variable) ?: Long.MAX_VALUE) <= upper

        is SearchDecision.IntAtLeast -> (context.intLowerBound(variable) ?: Long.MIN_VALUE) >= lower

        is SearchDecision.IntEqual -> context.intLowerBound(
            variable,
        ) == value && context.intUpperBound(variable) == value

        is SearchDecision.Theory -> {
            val literal = if (decision is RegisteredTheoryDecision) context.atomLiteral(this) else null
            literal != null && context.boolValue(literal ushr 1) == (literal and 1 == 0)
        }
    }

    private fun backtrack(): Boolean = when (advanceFrontier()) {
        TrailAdvance.Expanded -> true
        TrailAdvance.Paused, TrailAdvance.Cancelled, TrailAdvance.Exhausted -> false
        TrailAdvance.Budget -> {
            budgetInterrupted = true
            false
        }
    }

    // A component that keeps its explanations in its own database already propagates them; a second copy
    // here would deduce nothing new.
    private fun retainExplanation(explanation: SearchExplanation?) {
        if (session.explanationIsOwnedElsewhere) return
        session.learn(explanation)
    }

    private fun applyExplainedResolution(resolution: SearchConflictResolution?): LearnedOutcome {
        if (resolution !is SearchConflictResolution.Backjump) return LearnedOutcome.UNAPPLIED
        val result = applyLearnedConflict(resolution.conflict)
        return when {
            resumed(result) -> LearnedOutcome.RESUMED
            learnedApplied -> LearnedOutcome.ABANDONED
            else -> LearnedOutcome.UNAPPLIED
        }
    }

    private fun resolveConflict(): Boolean {
        val resolution = session.conflictResolution() ?: run {
            failuresWithoutReason++
            return false
        }
        if (resolution == SearchConflictResolution.Chronological) failuresWithoutReason++
        when (resolution) {
            SearchConflictResolution.Chronological -> return false

            SearchConflictResolution.Exhausted -> return false

            is SearchConflictResolution.Backjump -> {
                return resumed(applyLearnedConflict(resolution.conflict))
            }
        }
    }

    // The backjump has already dropped the frames above its level, so a caller that is not resumed backtracks
    // below it. An indeterminate propagation refuted nothing, so its region goes unsearched and the run cannot
    // claim exhaustion.
    private fun resumed(result: SearchLearnedConflictResult): Boolean = when (result) {
        SearchLearnedConflictResult.Resume -> true

        SearchLearnedConflictResult.Exhausted,
        SearchLearnedConflictResult.Chronological,
        -> false

        SearchLearnedConflictResult.Indeterminate -> {
            rememberIndeterminate()
            false
        }

        is SearchLearnedConflictResult.Backjump -> error("learned conflict cascade did not terminate")
    }

    private fun applyLearnedConflict(
        initial: SearchLearnedConflict,
        retainPropagation: Boolean = false,
    ): SearchLearnedConflictResult {
        var conflict = initial
        learnedApplied = false
        repeat(MAX_NODE_BACKJUMPS) { step ->
            // Retraction discards the frames at and above the target level, and their untried alternatives are
            // covered only if the consequence then asserts there. Otherwise only the current level is refuted, by
            // the original conflict or by the cascade step that produced this consequence, so the traversal steps
            // back from here instead.
            if (!conflict.asserting || conflict.decisionLevel !in 0..session.decisionLevel) {
                return SearchLearnedConflictResult.Chronological
            }
            val target = maxOf(conflict.decisionLevel, queryRoot)
            if (step > 0 && target == session.decisionLevel && conflict.decisionLevel < queryRoot) {
                return SearchLearnedConflictResult.Chronological
            }
            learnedApplied = true
            params.restart.recordConflict(conflict.lbd, session.trailSize)
            observer.onLearnedConflict(conflict)
            frontier.backjump(target)
            when (val result = conflict.apply(session)) {
                SearchLearnedConflictResult.Resume,
                SearchLearnedConflictResult.Exhausted,
                SearchLearnedConflictResult.Chronological,
                -> return result

                SearchLearnedConflictResult.Indeterminate -> {
                    pendingLearnedPropagation = (conflict as? SearchPendingLearnedPropagation)
                        ?.takeIf { retainPropagation && it.propagationPending }
                    return result
                }

                is SearchLearnedConflictResult.Backjump -> conflict = result.conflict
            }
        }
        return SearchLearnedConflictResult.Chronological
    }

    private fun pauseLearnedPropagation(): SearchRunEvent {
        if (pendingLearnedPropagation?.propagationPending == true && session.cancelled() &&
            lifecycle.onCancellation(session) == SearchRunDisposition.Pause
        ) {
            return SearchRunEvent.Paused
        }
        pendingLearnedPropagation = null
        return finish(SearchRunEvent.Indeterminate.Component, SearchComponentStop.Site.LearnedConflict)
    }

    private fun exhausted(): SearchRunEvent = if (sawIndeterminate || leafRetries?.unresolved == true) {
        SearchRunEvent.Indeterminate.Component
    } else {
        SearchRunEvent.Exhausted
    }

    private fun rememberIndeterminate() {
        sawIndeterminate = true
        val cause = session.executionControls.stopCause
        indeterminateCause = cause.takeUnless { it == SearchStopCause.Timeout || it == SearchStopCause.Cancelled }
            ?: SearchStopCause.RepresentationDecline
    }

    private fun finish(
        event: SearchRunEvent,
        site: SearchComponentStop.Site = SearchComponentStop.Site.Coverage,
    ): SearchRunEvent {
        if (event == SearchRunEvent.Exhausted) coverageComplete = true
        if (event == SearchRunEvent.Indeterminate.Component) {
            val stopCause = session.executionControls.stopCause
            if (stopCause == null) {
                session.executionControls.reportStop(
                    indeterminateCause ?: leafRetries?.stopCause ?: SearchStopCause.RepresentationDecline,
                )
            }
            if (recordComponentStops) {
                componentStop = SearchComponentStop(
                    site, stopCause, session.cancelled(), sawIndeterminate || leafRetries?.unresolved == true,
                    session.decisionLevel,
                )
            }
        }
        terminal = event
        return event
    }

    private fun cancelledEvent(
        disposition: SearchRunDisposition = lifecycle.onCancellation(session),
    ): SearchRunEvent = disposition.toEvent(SearchComponentStop.Site.ExecutionControl)
        ?: finish(SearchRunEvent.Indeterminate.Cancelled)

    private fun cancelledAssertion(): SearchRunEvent {
        pendingCancellation = false
        return cancelledEvent()
    }

    private fun stopAfterBacktrack(indeterminate: Boolean = false): SearchRunEvent {
        if (pendingCancellation) return cancelledAssertion()
        if (pendingAdvance) return SearchRunEvent.Paused
        // An exhausted frame stack has no pending region for a later slice to resume.
        if (frontier.empty && !budgetInterrupted) {
            coverageComplete = true
            return finish(exhausted())
        }
        if (session.cancelled()) {
            return cancelledEvent()
        }
        return when {
            budgetInterrupted -> finish(SearchRunEvent.Indeterminate.Budget)
            indeterminate -> finish(SearchRunEvent.Indeterminate.Component, SearchComponentStop.Site.LeafCheck)
            else -> finish(exhausted())
        }
    }

    private fun restart(): SearchRunEvent? = when (session.restartAt(queryRoot)) {
        ComponentResult.Consistent -> {
            frontier.clear()
            params.restart.onRestart()
            observer.onRestart(decisionsSinceRestart)
            decisionsSinceRestart = 0L
            params.restart.beginRun()
            lifecycle.onRestart(session).toEvent(SearchComponentStop.Site.Restart)
        }

        is ComponentResult.Conflict -> finish(SearchRunEvent.Exhausted)

        ComponentResult.Indeterminate -> if (session.cancelled()) {
            cancelledEvent()
        } else {
            finish(SearchRunEvent.Indeterminate.Component, SearchComponentStop.Site.RestartPropagation)
        }
    }

    private fun SearchRunDisposition.toEvent(site: SearchComponentStop.Site): SearchRunEvent? = when (this) {
        SearchRunDisposition.Continue -> null
        SearchRunDisposition.Exhausted -> finish(exhausted())
        SearchRunDisposition.Pause -> SearchRunEvent.Paused
        SearchRunDisposition.Indeterminate -> finish(SearchRunEvent.Indeterminate.Component, site)
    }

    internal fun retainBooleanRoot(literal: Int): Boolean {
        if (modelContinuation != SearchModelContinuation.Chronological || queryRoot != minimumDecisionLevel ||
            !started || !rootPropagated || terminal != null || sawIndeterminate || leafRetries?.pending == true ||
            pendingModel != null || lastModel != null || pendingModelBlockPropagation ||
            pendingCancellation || pendingCheck || pendingLeafConflict != null ||
            retryingAssertion || learnedPropagationPending ||
            budgetInterrupted) return false
        if (!frontier.retainBooleanRoot(literal, minimumDecisionLevel)) return false
        queryRoot = minimumDecisionLevel + 1
        session.queryRootLevel = queryRoot
        return true
    }

    internal fun releasePendingPropagation() {
        pendingLearnedPropagation = null
        pendingLeafConflict = null
        leafRetries?.clear()
        pendingRetryBlock = null
        pendingModelBlockPropagation = false
    }

    /** Reset traversal state after its components have been reseeded at root. */
    fun reset() {
        check(session.decisionLevel == minimumDecisionLevel) { "a search run may only reset at its root" }
        resetAt(minimumDecisionLevel)
    }

    internal fun resetAtCurrentLevel() {
        require(session.decisionLevel == 0 || modelContinuation == SearchModelContinuation.Chronological) {
            "scoped runs require chronological model continuation"
        }
        minimumDecisionLevel = session.decisionLevel
        resetAt(minimumDecisionLevel)
    }

    private fun resetAt(root: Int) {
        queryRoot = root
        session.queryRootLevel = root
        frontier.clear()
        decisions = 0L
        decisionsSinceRestart = 0L
        sawIndeterminate = false
        indeterminateCause = null
        leafRetries?.clear()
        retryingLeaves = false
        coverageComplete = false
        unresolvedModel = false
        pendingRetryBlock = null
        pendingModelBlockPropagation = false
        resumeAfterSolution = false
        lastModel = null
        pendingModel = null
        terminal = null
        componentStop = null
        componentStopReplayed = false
        budgetInterrupted = false
        pendingAdvance = false
        surfaceSkip = false
        pendingCancellation = false
        pendingCheck = false
        pendingLeafConflict = null
        retryingAssertion = false
        pendingLearnedPropagation = null
        started = false
        rootPropagated = false
        session.beginTraversal()
        cancellationPoller.reset()
        params.restart.beginRun()
    }

    private fun consumeDecision(decision: SearchDecision): Boolean {
        if (!decisionBudget.consume()) return false
        onChargedDecision?.invoke(decision)
        return true
    }

    private fun consumeBooleanDecision(literal: Int): Boolean {
        if (!decisionBudget.consume()) return false
        onChargedDecision?.invoke(SearchDecision.Bool(literal))
        return true
    }
}

/** Charges successful shared decisions to an optional solve-wide allowance. */
fun interface SearchDecisionBudget {
    /** Record one decision and return whether traversal may continue. */
    fun consume(): Boolean

    /** No additional solve-wide decision limit. */
    data object Unlimited : SearchDecisionBudget {
        override fun consume(): Boolean = true
    }
}

/** Observes shared traversal lifecycle events without owning its trail. */
interface SearchRunObserver {
    /** A shared decision was accepted at [decisionLevel]. */
    fun onCommit(decision: SearchDecision, decisionLevel: Int) {}

    /** A Boolean literal decision was accepted at [decisionLevel] without boxing into [SearchDecision.Bool]. */
    fun onCommitBoolean(literal: Int, decisionLevel: Int) = onCommit(SearchDecision.Bool(literal), decisionLevel)

    /** A branch assertion or candidate leaf was refuted. */
    fun onConflict(decision: SearchDecision?) {}

    /** A Boolean literal branch assertion was refuted without boxing into [SearchDecision.Bool]. */
    fun onConflictBoolean(literal: Int) = onConflict(SearchDecision.Bool(literal))

    /** A node policy supplied an asserting learned consequence. */
    fun onLearnedNodeBackjump() {}

    /** A component produced a learned consequence, before the runner retracts to its asserting level. */
    fun onLearnedConflict(conflict: SearchLearnedConflict) {}

    /** The runner returned the session to root after [decisions] decisions in the completed run. */
    fun onRestart(decisions: Long) {}

    /** The session assembled a complete model. */
    fun onModel(model: AssembledSearchModel) {}

    /** No-op lifecycle observer. */
    data object None : SearchRunObserver {
        override fun onCommitBoolean(literal: Int, decisionLevel: Int) = Unit
        override fun onConflictBoolean(literal: Int) = Unit
    }
}

/** Opt-in observation of branch attempts. */
interface SearchBranchAttemptObserver : SearchRunObserver {
    /** A tightening alternative is entering its assertion, including alternatives that conflict immediately. */
    fun onAttempt(decision: SearchDecision, context: SearchContext)

    /** A Boolean literal alternative is entering its assertion without boxing into [SearchDecision.Bool]. */
    fun onAttemptBoolean(literal: Int, context: SearchContext) = onAttempt(SearchDecision.Bool(literal), context)
}

// A backjump can discard the sibling without visiting it. Only the preferred literal needs to survive.
internal class BooleanAlternatives(internal val preferred: Int) : AbstractList<SearchDecision.Bool>(), RandomAccess {
    override val size: Int get() = 2

    override fun get(index: Int): SearchDecision.Bool {
        if (index !in indices) throw IndexOutOfBoundsException("Boolean alternative $index")
        return SearchDecision.Bool(preferred xor index)
    }
}

internal const val NO_BOOLEAN_LITERAL = -1
internal const val FALLBACK_BOOLEAN_SPLIT = -2

internal fun BooleanBranching.nextBooleanLiteralOrFallback(context: SearchContext): Int = when (this) {
    is HeuristicBooleanBranching -> nextBooleanLiteral(context)
    is BooleanBranching.SourceOrder -> nextBooleanLiteral(context)
    is HintedBooleanBranching -> nextBooleanLiteral(context)
    BooleanBranching.None -> NO_BOOLEAN_LITERAL
    else -> FALLBACK_BOOLEAN_SPLIT
}

/** Supplies Boolean alternatives before component-owned residual splits. */
fun interface BooleanBranching {
    /** Exhaustive alternatives for one unassigned Boolean, or null when Boolean branching is complete. */
    fun alternatives(context: SearchContext): List<SearchDecision>?

    /** Source-order Boolean variables with false before true. */
    class SourceOrder(private val numBoolVars: Int) : BooleanBranching {
        internal fun nextBooleanLiteral(context: SearchContext): Int {
            if (context is SearchSession) {
                val trail = context.trail
                for (variable in 0 until numBoolVars) {
                    if (trail.rawBoolValue(variable) < 0) return (variable shl 1) or 1
                }
                return NO_BOOLEAN_LITERAL
            }
            for (variable in 0 until numBoolVars) {
                if (context.boolValue(variable) == null) return (variable shl 1) or 1
            }
            return NO_BOOLEAN_LITERAL
        }

        override fun alternatives(context: SearchContext): List<SearchDecision>? {
            val literal = nextBooleanLiteral(context)
            return if (literal >= 0) BooleanAlternatives(literal) else null
        }
    }

    /** Leave Boolean selection to a component-owned [SearchBrancher]. */
    data object None : BooleanBranching {
        override fun alternatives(context: SearchContext): List<SearchDecision>? = null
    }
}

/** A model or terminal verdict from a resumable [SearchRun]. */
sealed interface SearchRunEvent {
    /** A complete model; call [SearchRun.next] again to continue enumeration. */
    data class Satisfied(
        /** The complete model assembled by the participating search components. */
        val model: AssembledSearchModel,
    ) : SearchRunEvent

    /** Every branch was refuted. */
    data object Exhausted : SearchRunEvent

    /** The mode yielded cooperatively and may resume by calling [SearchRun.next]. */
    data object Paused : SearchRunEvent

    /** ExecutionControl, a limit, or a component prevented an exact verdict. */
    sealed interface Indeterminate : SearchRunEvent {
        /** A component could not decide a candidate leaf exactly. */
        data object Component : Indeterminate

        /** The shared decision allowance was spent. */
        data object Budget : Indeterminate

        /** The solve cancellation token fired. */
        data object Cancelled : Indeterminate
    }
}

/** Terminal result of [SearchSession.solveBoolean]. */
sealed interface BooleanSearchResult {
    /**
     * Every component accepted the complete shared assignment.
     *
     * @property model Values contributed by every active component.
     */
    data class Satisfied(val model: AssembledSearchModel) : BooleanSearchResult

    /** Every complete Boolean assignment was refuted. */
    data object Exhausted : BooleanSearchResult

    /** A component or a solve-wide limit prevented an exact verdict. */
    data object Indeterminate : BooleanSearchResult
}

/** Terminal result of [SearchSession.solve]. */
sealed interface SearchResult {
    /**
     * Every component accepted the complete shared assignment.
     *
     * @property model Values contributed by every active component.
     */
    data class Satisfied(val model: AssembledSearchModel) : SearchResult

    /** Every component-provided branch was refuted. */
    data object Exhausted : SearchResult

    /** A component or a solve-wide limit prevented an exact verdict. */
    data object Indeterminate : SearchResult
}

/** Terminal result of [SearchSession.solveWithAssumptions]. */
sealed interface AssumptionSearchResult {
    /**
     * Every component accepted a complete assignment satisfying the active assumptions.
     *
     * @property model Values contributed by every active component.
     */
    data class Satisfied(val model: AssembledSearchModel) : AssumptionSearchResult

    /**
     * No assignment satisfies the active assumptions.
     *
     * @property unsatCore A sound subset of the passed assumption literals whose conjunction is unsatisfiable.
     */
    class Unsatisfiable(val unsatCore: IntArray) : AssumptionSearchResult

    /** A component or a solve-wide limit prevented an exact verdict. */
    data object Indeterminate : AssumptionSearchResult
}

/* What one learned conflict did to the run. */
private enum class LearnedOutcome {
    /* The search resumes from the backjump level. */
    RESUMED,

    /* The conflict was never applied; the original conflict is still live. */
    UNAPPLIED,

    /* The backjump ran but did not resume, so the caller backtracks below it. */
    ABANDONED,
}
