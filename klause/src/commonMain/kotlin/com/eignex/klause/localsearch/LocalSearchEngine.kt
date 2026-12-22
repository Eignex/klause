@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.objective.MutableObjectiveBound
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.movesource.GreedyInit
import com.eignex.klause.localsearch.schedule.AdaptivePolicy
import com.eignex.klause.localsearch.schedule.RoundAccumulator
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.RootLpPoint
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SearchStream
import com.eignex.klause.solver.SharedRootLpPoint
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.asSearchStream
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.math.round
import kotlin.random.Random

// Assignments and payloads belong to each draw; strategy and restart policy belong to the engine. A resumable handle
// owns the engine exclusively until completion, failure or close. Local search never refutes a model whose
// refutesModel is false.
internal class LocalSearchEngine(
    val model: LocalSearchModel,
    val strategy: SourceDrivenStrategy = Cbls(),
    val optimizeStrategy: SourceDrivenStrategy? = null,
    val restartPolicy: RestartPolicy = FixedCadenceRestart(),
    val greedyRepairOnRestart: Boolean = true,
    val definitionalSweep: DefinitionalSweep? = null,
    val perMoveInvariants: Boolean = false,
    val seedImplicitOnRestart: Boolean = false,
    completion: CandidateCompletion? = null,
) {
    private val searchOwned = AtomicBoolean(false)

    private inner class SearchOwnership {
        private var released = false

        fun release() {
            if (released) return
            released = true
            repairTrace?.finish(tracedRestart, RepairEndpoint.Censored)
            tracedRestart = null
            searchOwned.store(false)
        }
    }

    private fun acquireSearch(): SearchOwnership {
        check(searchOwned.compareAndSet(expectedValue = false, newValue = true)) {
            "the local-search solver already has an active search"
        }
        return SearchOwnership()
    }

    private inline fun <T> exclusiveSearch(action: () -> T): T {
        val ownership = acquireSearch()
        try {
            return action()
        } finally {
            ownership.release()
        }
    }

    private fun <T> guarded(sequence: Sequence<T>): Sequence<T> = Sequence {
        val cursor = exclusiveSearch { sequence.iterator() }
        object : Iterator<T> {
            override fun hasNext(): Boolean = exclusiveSearch { cursor.hasNext() }
            override fun next(): T = exclusiveSearch {
                if (!cursor.hasNext()) throw NoSuchElementException()
                cursor.next()
            }
        }
    }

    internal val problem: Problem = model.problem
    internal var projection: LocalSearchPreparation =
        LocalSearchPreparation(problem, model.domains, selection = model.selection)
    internal var invariantNetwork = InvariantNetworkPreparation(
        definitionalSweep, problem.numIntVars, problem.numBoolVars,
    )

    // A finite projection may require theory-owned completion before publication.
    internal val completion: CandidateCompletion? = completion

    internal val unscoredCandidateCheck = UnscoredCandidateCheck(
        problem,
        model.selection,
        (completion as? FiniteFactorEnforcer)?.enforcingFiniteFactors(problem).orEmpty(),
    ).takeIf { it.required }

    // Without a completion provider, discrete-only Float64 rows must be certified exactly before publication
    // so floating-point cancellation or integer-to-double rounding cannot pass an invalid witness.
    internal val discreteFloatFactorIds: IntArray = if (completion != null) {
        emptyIntArray()
    } else {
        problem.factors.indices.filter { id ->
            val factor = problem.factors[id]
            factor is Linear && factor.hasRealStorage && factor.realVars.isEmpty()
        }.toIntArray()
    }

    // Opt-in ratchet for violation-native arms: each feasible incumbent tightens this bound below it, so the
    // objective re-enters the violation set and the feasibility fight repairs it.
    var objectiveBound: MutableObjectiveBound? = null

    private val greedyInit: GreedyInit = GreedyInit()

    internal val configuredRestart: RestartPolicy =
        strategy.schedule.restart ?: restartPolicy
    internal var repairTrace: RepairTrace? = null
    internal var compoundTally: CompoundTally? = null
    internal var sharedRootLpPoint: SharedRootLpPoint? = null
    private var tracedRestart: RepairTrace.Attempt? = null

    internal fun traceStart(state: LocalSearchState, anchor: Sample?, seed: Long?, owner: String) {
        val trace = repairTrace ?: return
        if (!trace.admits(problem.numBoolVars, problem.numIntVars, problem.numRealVars)) return
        tracedRestart = trace.begin(owner, seed, state.assignment.snapshot(), anchor)
    }

    internal fun traceStage(stage: String, state: LocalSearchState) {
        if (tracedRestart != null) {
            repairTrace?.record(
                tracedRestart, stage, state.assignment.snapshot(),
                state.cost.takeUnless { stage == "perturbed" },
            )
        }
    }

    internal fun traceEnd(endpoint: RepairEndpoint, state: LocalSearchState) {
        if (tracedRestart != null) {
            repairTrace?.finish(tracedRestart, endpoint, state.assignment.snapshot(), state.cost)
            tracedRestart = null
        }
    }

    // Every restart call site gets the same post-randomization seeding, sweep and recompute.
    internal val restarts: RestartPolicy = if (definitionalSweep == null && !seedImplicitOnRestart) {
        configuredRestart
    } else {
        object : RestartPolicy {
            override fun shouldRestart(stepsSinceLastRestart: Int): Boolean =
                configuredRestart.shouldRestart(stepsSinceLastRestart)

            override fun onLocalOptimum(state: LocalSearchState, sample: Sample, objective: Double) =
                configuredRestart.onLocalOptimum(state, sample, objective)

            override fun onFeasibleStall(state: LocalSearchState, sample: Sample, objective: Double) =
                configuredRestart.onFeasibleStall(state, sample, objective)

            override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
                val previousBest = state.bestCostSeen
                configuredRestart.restart(state, bestSoFar)
                traceStage("perturbed", state)
                prepareAssignment(state)
                state.recompute()
                state.bestCostSeen = minOf(previousBest, state.cost)
            }
        }
    }

    private fun prepareAssignment(state: LocalSearchState) {
        if (seedImplicitOnRestart) state.seedImplicitFeasible()
        definitionalSweep?.sweepPinned(state.assignment, state.rootDomains, problem.factors, state.assumptions)
    }

    private suspend fun <T> SequenceScope<T?>.initialRestart(
        state: LocalSearchState,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
    ) {
        // These reset policies start from an unanchored random draw; scoring before the sweep is redundant.
        val randomDraw = configuredRestart is FixedCadenceRestart || configuredRestart is AdaptivePerturbationRestart ||
            configuredRestart is IteratedLocalSearchRestart || configuredRestart is StagnationRestart ||
            configuredRestart is LubyRestart
        if (!randomDraw || (!slicedInitialization(checkpoint) && definitionalSweep == null && !seedImplicitOnRestart)) {
            restarts.restart(state, bestSoFar = null)
            return
        }
        prepareSteps(state.initialAssignmentSteps(null), params, checkpoint)
        prepareInitialAssignment(state, params, checkpoint)
        recomputeInitial(state, params, checkpoint)
        (configuredRestart as? LubyRestart)?.advanceCadence()
    }

    private fun slicedInitialization(checkpoint: LocalSearchCheckpoint?): Boolean =
        checkpoint != null

    private suspend fun <T> SequenceScope<T?>.recomputeInitial(
        state: LocalSearchState,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
    ) {
        if (!slicedInitialization(checkpoint)) {
            state.recompute()
            return
        }
        // Partial degrees and payloads stay private to the suspended stream until every factor is initialized.
        for (from in 0 until problem.numFactors step INITIAL_FACTOR_BATCH) {
            while (params.cancellation()) yield(null)
            state.initializeFactors(from, minOf(from + INITIAL_FACTOR_BATCH, problem.numFactors))
        }
        state.finishRecompute()
    }

    private suspend fun <T> SequenceScope<T?>.preparedProjection(
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
    ): LocalSearchProblem {
        if (checkpoint == null) return checkNotNull(projection.get(ExecutionControl.Never))
        while (true) {
            projection.get(params.cancellation)?.let { return it }
            yield(null)
        }
    }

    private suspend fun <T> SequenceScope<T?>.installInvariants(
        state: LocalSearchState,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
    ) {
        if (!perMoveInvariants) return
        val cancellation = if (checkpoint == null) ExecutionControl.Never else params.cancellation
        while (!invariantNetwork.get(cancellation)) yield(null)
        state.invariants = invariantNetwork.value
    }

    internal suspend fun <T> SequenceScope<T?>.prepareSteps(
        steps: Sequence<Unit>,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
    ) {
        val cursor = steps.iterator()
        while (true) {
            while (checkpoint != null && params.cancellation()) yield(null)
            if (!cursor.hasNext()) return
            cursor.next()
        }
    }

    internal suspend fun <T> SequenceScope<T?>.applyMoveSteps(
        state: LocalSearchState,
        move: Move,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
        timing: LocalSearchPhaseTimer?,
        onPause: () -> Unit,
    ) {
        if (move is Move.Compound) state.compoundTally?.recordApplied()
        if (checkpoint == null || !state.hasSteppedInvariants) {
            timing.inPhase("application") { state.apply(move) }
            return
        }
        val cursor = state.applySteps(move).iterator()
        while (true) {
            while (params.cancellation()) {
                onPause()
                yield(null)
            }
            val remaining = timing.inPhase("application") { cursor.hasNext() }
            if (!remaining) return
            cursor.next()
        }
    }

    internal suspend fun <T, R : Any> SequenceScope<T?>.preparedValue(
        steps: Sequence<R?>,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
        onPause: () -> Unit = {},
    ): R {
        val cursor = steps.iterator()
        while (true) {
            while (checkpoint != null && params.cancellation()) {
                onPause()
                yield(null)
            }
            cursor.next()?.let { return it }
        }
    }

    private suspend fun <T> SequenceScope<T?>.prepareInitialAssignment(
        state: LocalSearchState,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
    ) {
        if (seedImplicitOnRestart) prepareSteps(state.seeding.seedSteps(state), params, checkpoint)
        definitionalSweep?.let {
            prepareSteps(
                it.pinnedSteps(state.assignment, state.rootDomains, problem.factors, state.assumptions),
                params, checkpoint,
            )
        }
    }

    private suspend fun <T> SequenceScope<T?>.newState(
        params: LocalSearchParams,
        effectiveAssumptions: Assumptions,
        seed: Long,
        checkpoint: LocalSearchCheckpoint?,
        timing: LocalSearchPhaseTimer?,
    ): LocalSearchState {
        val prepared = preparedProjection(params, checkpoint)
        val state = preparedValue(
            LocalSearchState.preparation(model, Random(seed), effectiveAssumptions, prepared), params, checkpoint,
        )
        state.phaseTimer = timing
        state.inspectionWork = checkpoint
        state.chargeFactorRefreshes = params.cancellation.workScheduled
        state.repairWork = checkpoint?.repairWork
        state.compoundTally = compoundTally
        state.violationSoftCap = params.violationSoftCap
        state.weights.normalizeWeightsByClass = params.normalizeWeightsByClass
        installInvariants(state, params, checkpoint)
        if (state.invariants?.hasBooleanLiterals == true) {
            state.booleanRepairs = preparedValue(BooleanRepairClosure.preparation(state), params, checkpoint).closure
        }
        if (state.booleanRepairs == null && !params.cancellation.workScheduled) {
            state.inspectionWork = null
            state.repairWork = null
        }
        timing?.inspectionVisits = checkpoint?.takeIf { state.inspectionWork != null }?.let { { it.inspectionVisits } }
        timing?.repairVisits = checkpoint?.takeIf { state.repairWork != null }?.let { { it.repairVisits } }
        return state
    }

    private suspend fun <T> SequenceScope<T?>.seedInitial(
        state: LocalSearchState,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
        reconcile: Boolean,
    ): Boolean {
        val sample = params.initialAssignment ?: return false
        if (sample.numBoolVars != problem.numBoolVars || sample.numIntVars != problem.numIntVars) return false
        if (checkpoint == null) {
            seedFrom(state, sample, recompute = false)
            if (reconcile) {
                definitionalSweep?.sweepPinned(state.assignment, state.rootDomains, problem.factors, state.assumptions)
            }
            state.recompute()
        } else {
            prepareSteps(state.initialAssignmentSteps(sample), params, checkpoint)
            if (reconcile) {
                definitionalSweep?.let {
                    prepareSteps(
                        it.pinnedSteps(state.assignment, state.rootDomains, problem.factors, state.assumptions),
                        params, checkpoint,
                    )
                }
            }
            recomputeInitial(state, params, checkpoint)
        }
        return true
    }

    internal fun phaseTimer(params: LocalSearchParams, sink: SolveStatsSink?): LocalSearchPhaseTimer? {
        if (!params.reportPhaseTimes || sink == null) return null
        return LocalSearchPhaseTimer().also {
            sink.ls.phaseNanos = it::snapshot
            sink.ls.objectiveScoring = it::objectiveScoringSnapshot
        }
    }

    fun describe(params: LocalSearchParams): String {
        val sources = strategy.sources.joinToString(",") { it.source.id.label }
        return """
            local-search
              sources:    [$sources]
              scoring:    ${strategy.scoring}
              acceptance: ${strategy.acceptance}
              restart:    ${restartPolicy::class.simpleName}
              max-flips:  ${params.maxFlips}
        """.trimIndent()
    }

    fun solve(params: LocalSearchParams, warm: WarmState?): SolveResult = exclusiveSearch {
        solveExclusive(params, warm)
    }.withSourceSemantics(problem.semantics)

    private fun solveExclusive(params: LocalSearchParams, warm: WarmState?): SolveResult {
        val sink = SolveStatsSink(backend = "ls")
        sink.start()
        if (!localSearchSupports(model, completion != null)) {
            // Decline a model local search cannot score soundly (see `localSearchSupports`) rather than
            // report a "solution" that may violate it.
            sink.stop()
            return SolveResult.Unknown(TerminationReason.Unsupported, sink.snapshot())
        }
        val eff = model.pinsUnder(params.assumptions)
        if (eff == null) {
            sink.stop()
            return if (model.refutesModel) {
                SolveResult.Unsat(stats = sink.snapshot())
            } else {
                // A root refuted inside windows the engine chose covers none of the model: nothing was exhausted.
                SolveResult.Unknown(TerminationReason.Unsupported, sink.snapshot())
            }
        }
        val sample = streamImpl(params, eff, warm, sink).filterNotNull().firstOrNull()
        sink.stop()
        return if (sample != null) {
            SolveResult.Sat(sample, sink.snapshot())
        } else {
            sink.timedOut = true
            SolveResult.Unknown(TerminationReason.BudgetExhausted, sink.snapshot())
        }
    }

    fun samples(params: LocalSearchParams, warm: WarmState?): Sequence<Sample> {
        // Same soundness boundary as `solve`: stream nothing rather than assignments that may violate factors.
        if (!localSearchSupports(model, completion != null)) return emptySequence()
        val eff = model.pinsUnder(params.assumptions) ?: return emptySequence()
        return guarded(streamImpl(params, eff, warm).filterNotNull().map { it.withSourceSemantics(problem.semantics) })
    }

    fun openSamples(
        params: LocalSearchParams,
        warm: WarmState?,
        transform: (Sequence<Sample>) -> Sequence<Sample> = { it },
    ): SearchStream<Sample> {
        val ownership = acquireSearch()
        return runCatching {
            val supported = localSearchSupports(model, completion != null)
            val effective = if (supported) model.pinsUnder(params.assumptions) else null
            val sequence = if (effective == null) emptySequence()
            else streamImpl(params, effective, warm).filterNotNull()
            transform(sequence).map { it.withSourceSemantics(problem.semantics) }
                .asSearchStream(release = ownership::release)
        }.getOrElse {
            ownership.release()
            throw it
        }
    }

    fun resumableSolve(params: LocalSearchParams, warm: WarmState? = null): ResumableSolve {
        val ownership = acquireSearch()
        return runCatching { openResumableSolve(params, warm, ownership) }.getOrElse {
            ownership.release()
            throw it
        }
    }

    private fun openResumableSolve(
        params: LocalSearchParams,
        warm: WarmState?,
        ownership: SearchOwnership,
    ): ResumableSolve {
        val sink = SolveStatsSink(backend = "ls")
        sink.start()
        val supported = localSearchSupports(model, completion != null)
        val effective = if (supported) model.pinsUnder(params.assumptions) else null
        val maxInstructions = moveCap(params)
        val control = LocalSearchRunControl(params.cancellation)
        val cursor = effective?.let {
            streamImpl(
                params.copy(cancellation = control.cancellation),
                it,
                warm = warm,
                sink = sink,
                checkpoint = control,
            ).iterator()
        }
        return LocalSearchSolveRun(
            params, supported, effective != null, model.refutesModel, maxInstructions,
            cursor, sink, control, ownership::release, problem.semantics,
        )
    }

    // Yields a BestFound per strict improvement, then exactly one terminal verdict. Local search is incomplete:
    // Infeasible only when root propagation refutes a model whose domains it declared; otherwise a final BestFound
    // repeating the last incumbent with the real termination reason, or Unknown without feasibility.
    fun improvements(
        objective: Objective,
        params: LocalSearchParams,
        warm: WarmState? = null,
    ): Sequence<MinimizeResult> {
        requireScoreDescent(objective)
        return guarded(
            minimizeStream(objective, params, warm, SolveStatsSink(backend = "ls")).filterNotNull()
                .map { it.withSourceSemantics(problem.semantics) },
        )
    }

    // Exact linear and weighted-clause objectives have their own move scoring; any other objective is a score.
    private fun scorerOf(objective: Objective): ObjectiveScorer? =
        if (objective is LinearObjective || objective is PreparedWeightedClauseObjective) null
        else ObjectiveScorer.of(objective, problem.semantics)

    // Whether this engine completes the candidates of a run itself. Only a caller's score grades continuous columns
    // directly; any other run is declined unless its caller supplies a completion.
    internal fun completesByDefault(scorer: ObjectiveScorer?): Boolean =
        completion == null && scorer != null && problem.numRealVars > 0

    // The ratchet is a linear row, so a strategy that optimizes only through it would sit still at feasibility.
    private fun requireScoreDescent(objective: Objective) {
        if (scorerOf(objective) == null) return
        val role = if (optimizeStrategy != null) "optimizeStrategy" else "strategy"
        require((optimizeStrategy ?: strategy).feasibleDescent == FeasibleDescent.SelfOwned) {
            "$role declares FeasibleDescent.RatchetAsConstraint, which descends only a LinearObjective; minimizing " +
                "another Objective needs FeasibleDescent.SelfOwned, such as optimizeStrategy = Cbls()"
        }
    }

    fun openImprovements(
        objective: Objective,
        params: LocalSearchParams,
        warm: WarmState?,
    ): SearchStream<MinimizeResult> {
        requireScoreDescent(objective)
        val ownership = acquireSearch()
        val sink = SolveStatsSink(backend = "ls")
        var finished = false
        return minimizeStream(objective, params, warm, sink, onFinished = { finished = true })
            .filterNotNull().map { it.withSourceSemantics(problem.semantics) }.asSearchStream(
                release = {
                    try {
                        if (!finished) sink.stop()
                    } finally {
                        ownership.release()
                    }
                },
                terminal = { finished },
            )
    }

    @Suppress("LongParameterList")
    private fun minimizeStream(
        objective: Objective,
        params: LocalSearchParams,
        warm: WarmState?,
        sink: SolveStatsSink,
        checkpoint: LocalSearchCheckpoint? = null,
        onFinished: () -> Unit = {},
        timing: LocalSearchPhaseTimer? = phaseTimer(params, sink),
    ): Sequence<MinimizeResult?> = sequence {
        sink.start()
        val scorer = scorerOf(objective)
        if (!localSearchSupports(model, completion != null || completesByDefault(scorer))) {
            // Same soundness boundary as `solve`: an incumbent could violate factors local search cannot score.
            sink.stop()
            onFinished()
            yield(MinimizeResult.Unknown(TerminationReason.Unsupported, sink.snapshot()))
            return@sequence
        }
        val eff = model.pinsUnder(params.assumptions)
        if (eff == null) {
            sink.stop()
            onFinished()
            yield(
                if (model.refutesModel) {
                    MinimizeResult.Infeasible(stats = sink.snapshot())
                } else {
                    // Not SearchExhausted, which a portfolio reads as the whole space covered.
                    MinimizeResult.Unknown(TerminationReason.Unsupported, sink.snapshot())
                },
            )
            return@sequence
        }
        // The gradient view reads defined variables off their definitions, so it agrees with the linear objective
        // only while per-move invariants hold them there, and presolve may have eliminated a definition it reads.
        // It only guides moves; every incumbent is valued by the linear objective.
        val gradient = params.lsObjective?.takeIf {
            scorer == null && params.objectiveGuidance == ObjectiveGuidance.Functional && perMoveInvariants &&
                definitionalSweep != null
        }
        runMinimizeStream(
            this@LocalSearchEngine, gradient ?: objective, objective, params, eff, warm, sink,
            checkpoint, onFinished, timing, scorer,
        )
    }.withActiveLocalSearchTime(timing)

    fun resumable(objective: Objective, params: LocalSearchParams, warm: WarmState? = null): ResumableSearch {
        requireScoreDescent(objective)
        val ownership = acquireSearch()
        return runCatching { openResumable(objective, params, warm, ownership) }.getOrElse {
            ownership.release()
            throw it
        }
    }

    private fun openResumable(
        objective: Objective,
        params: LocalSearchParams,
        warm: WarmState?,
        ownership: SearchOwnership,
    ): ResumableSearch {
        val sink = SolveStatsSink(backend = "ls")
        val control = LocalSearchRunControl(params.cancellation)
        val cursor = minimizeStream(
            objective,
            params.copy(cancellation = control.cancellation),
            warm,
            sink,
            control,
            onFinished = control::finishStream,
        ).iterator()
        return LocalSearchOptimizeRun(params, cursor, sink, control, ownership::release, problem.semantics)
    }

    // The moves one run may make: its own caps, and what is left of the solve's node budget.
    internal fun moveCap(params: LocalSearchParams): Long = minOf(
        params.maxFlips,
        params.maxInstructions ?: Long.MAX_VALUE,
        params.nodeBudget?.allowance?.movesLeft() ?: Long.MAX_VALUE,
    )

    @Suppress("LongParameterList")
    internal suspend fun <T> SequenceScope<T?>.newMinimizeState(
        objective: Objective,
        params: LocalSearchParams,
        effectiveAssumptions: Assumptions,
        warm: WarmState?,
        checkpoint: LocalSearchCheckpoint?,
        timing: LocalSearchPhaseTimer? = null,
        scorer: ObjectiveScorer? = null,
    ): LocalSearchState = timing.inPhase("seeding") {
        val seed = params.randomSeed ?: Random.Default.nextLong()
        val state = timing.inPhase("preparation") {
            newState(params, effectiveAssumptions, seed, checkpoint, timing)
        }
        warm?.let { prepareSteps(it.applySteps(state), params, checkpoint) }
        // A reused policy may still hold an incumbent of another arity from a previous solve.
        configuredRestart.reset()
        // Strategies consulting shapedBreakScore see the objective before feasibility.
        timing?.recordObjectiveScoring(if (objective is FunctionalObjective) "functional" else "plain")
        val preparedWeighted = objective as? PreparedWeightedClauseObjective
        if (preparedWeighted != null) {
            state.weightedScoring = WeightedClauseScoring(
                preparedWeighted.objective, preparedWeighted.occurrences, state.assignment, params.cancellation,
                checkpoint,
            )
            state.inspectionWork = checkpoint ?: params.cancellation.accounting
        }
        state.scoredGuide = scorer?.let { ScoredObjectiveGuide(state, it) }
        state.shaping.objective = state.weightedScoring ?: state.scoredGuide ?: objective
        state.shaping.shapingLambda = (params.costShaping as? CostShaping.Linear)?.lambda ?: 0.0
        state.shaping.feasibilityGated = params.costShaping.feasibilityGated
        timing.inPhase("preparation") {
            prepareSteps(state.prepareObjectiveDelta(state.scoredGuide ?: objective), params, checkpoint)
        }
        val seeded = seedInitial(state, params, checkpoint, reconcile = true)
        if (!seeded) initialRestart(state, params, checkpoint)
        // Greedy repair is objective-blind, so on a feasible warm seed it would wander across equal-cost
        // assignments and discard the seed's objective.
        if (greedyRepairOnRestart && isLargeEnoughForGreedy() && !seeded) greedyRepairPass(state, params, checkpoint)
        state
    }

    internal suspend fun <T> SequenceScope<T?>.newSatisfyState(
        params: LocalSearchParams,
        effectiveAssumptions: Assumptions,
        warm: WarmState?,
        seed: Long,
        checkpoint: LocalSearchCheckpoint?,
        timing: LocalSearchPhaseTimer? = null,
    ): LocalSearchState = timing.inPhase("seeding") {
        val state = timing.inPhase("preparation") {
            newState(params, effectiveAssumptions, seed, checkpoint, timing)
        }
        warm?.let { prepareSteps(it.applySteps(state), params, checkpoint) }
        // An incumbent from another solve may have a different arity; ScheduleBundle leaves this reset to the engine.
        configuredRestart.reset()
        // A caller-supplied starting point stands in for the first random restart; later restarts are the policy's.
        val seeded = seedInitial(state, params, checkpoint, reconcile = false)
        if (!seeded) initialRestart(state, params, checkpoint)
        state
    }

    // Every minimize restart site pairs the restart with the size-gated greedy repair.
    @Suppress("LongParameterList")
    internal suspend fun SequenceScope<MinimizeResult?>.restartAndRepair(
        state: LocalSearchState,
        anchor: Sample?,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
        onPause: () -> Unit,
        lpSeed: RootLpPoint? = null,
    ) = state.phaseTimer.inPhase("seeding") {
        traceEnd(RepairEndpoint.Restarted, state)
        traceStart(state, anchor, params.randomSeed, "restart")
        if (lpSeed != null && anchor == null) {
            seedFromRootLpPoint(state, lpSeed)
        } else {
            restarts.restart(state, anchor)
        }
        if (definitionalSweep == null && !seedImplicitOnRestart) {
            traceStage("perturbed", state)
        }
        traceStage("prepared", state)
        val repaired = !greedyRepairOnRestart || !isLargeEnoughForGreedy() ||
            greedyRepairPass(state, params, checkpoint, onPause)
        if (repaired) traceStage("repaired", state)
    }

    private fun seedFromRootLpPoint(state: LocalSearchState, point: RootLpPoint) {
        val previousBest = state.bestCostSeen
        state.randomizeAssignment()
        val nBool = minOf(problem.numBoolVars, point.boolValues.size)
        for (b in 0 until nBool) {
            if (point.boolKnown[b] && !state.assumptions.isFrozenBool(b)) {
                state.assignment.setBool(b, point.boolValues[b] >= 0.5)
            }
        }
        val nInt = minOf(problem.numIntVars, point.intValues.size)
        for (v in 0 until nInt) {
            if (point.intKnown[v] && !state.assumptions.isFrozenInt(v)) {
                val rounded = round(point.intValues[v])
                val target = when {
                    rounded >= Long.MAX_VALUE.toDouble() -> Long.MAX_VALUE
                    rounded <= Long.MIN_VALUE.toDouble() -> Long.MIN_VALUE
                    else -> rounded.toLong()
                }
                state.assignment.setInt(v, state.rootDomains[v].clamp(target))
            }
        }
        val nReal = minOf(problem.numRealVars, point.realValues.size)
        for (r in 0 until nReal) {
            if (point.realKnown[r] && point.realValues[r].isFinite()) {
                state.assignment.setReal(r, point.realValues[r].coerceIn(problem.realLower[r], problem.realUpper[r]))
            }
        }
        prepareAssignment(state)
        state.recompute()
        state.bestCostSeen = minOf(previousBest, state.cost)
    }

    // Tiny problems reach feasibility before the greedy sweep pays for itself.
    private fun isLargeEnoughForGreedy(): Boolean = (problem.numBoolVars + problem.numIntVars) >= 32

    // False, leaving the state untouched, when the sample's arity does not match.
    private fun seedFrom(state: LocalSearchState, sample: Sample, recompute: Boolean = true): Boolean {
        if (sample.numBoolVars != problem.numBoolVars || sample.numIntVars != problem.numIntVars) return false
        for (b in 0 until problem.numBoolVars) state.assignment.setBool(b, sample.boolValue(b))
        for (i in 0 until problem.numIntVars) state.assignment.setInt(i, sample.intValue(i))
        // Respect caller pins as restart() does, so a seed can't violate assumptions.
        state.assumptions.forEachBool { id, value ->
            if (state.assignment.boolValue(id) != value) state.assignment.flipBool(id)
        }
        state.assumptions.forEachInt { id, value -> state.assignment.setInt(id, value) }
        state.seedReals(sample)
        state.resetStepCounters()
        if (recompute) state.recompute()
        return true
    }

    private suspend fun <T> SequenceScope<T?>.greedyRepairPass(
        state: LocalSearchState,
        params: LocalSearchParams,
        checkpoint: LocalSearchCheckpoint?,
        onPause: () -> Unit = {},
    ): Boolean {
        if (checkpoint == null) {
            return greedyInit.pass(state).advance { params.cancellation() }
        }
        val pass = preparedValue(greedyInit.preparation(state), params, checkpoint, onPause)
        while (!pass.advance { params.cancellation() }) {
            onPause()
            yield(null)
        }
        return true
    }

    // Created only for strategies that want round feedback, so non-adaptive ones allocate nothing. A restart ends
    // the current round.
    internal class RoundFeedback(
        private val strategy: SourceDrivenStrategy?,
        private val restartObserver: AdaptivePolicy?,
    ) {
        private val acc = RoundAccumulator()
        private var sinceRound = 0

        // A non-worsening move is the round's acceptance signal.
        fun record(costBefore: Long, costAfter: Long, step: Long) {
            acc.record((costAfter - costBefore).toDouble(), costAfter <= costBefore)
            acc.observeCost(costAfter.toDouble())
            if (++sinceRound >= ROUND_FEEDBACK_STEPS) {
                strategy?.observeRound(acc, step)
                // Temperature-agnostic restart policy keys off the round's cost trend.
                restartObserver?.observe(acc.snapshot(temperature = 1.0, step = step))
                acc.clear()
                sinceRound = 0
            }
        }

        fun endRound() {
            acc.clear()
            sinceRound = 0
        }

        companion object {
            fun of(strategy: SourceDrivenStrategy, restart: RestartPolicy): RoundFeedback? {
                val s = strategy.takeIf { it.wantsRoundFeedback }
                val r = restart as? AdaptivePolicy
                return if (s != null || r != null) RoundFeedback(s, r) else null
            }
        }
    }

    internal companion object {
        const val INITIAL_FACTOR_BATCH: Int = 256

        const val CANCEL_CHECK_INTERVAL: Int = 1024

        // The optimize loop shrinks its poll window toward this, so the deadline holds within about this margin.
        const val CANCEL_CHECK_TARGET_MS: Long = 50

        // A power of two: it masks the countdown.
        const val CANCEL_CLOCK_STRIDE: Int = 16

        // Loose enough that a normally tuned window never trips it.
        const val CANCEL_OVERRUN_FACTOR: Long = 4

        // Large enough for a stable acceptance-ratio estimate, small enough that schedules react often.
        const val ROUND_FEEDBACK_STEPS: Int = 1024
    }
}
