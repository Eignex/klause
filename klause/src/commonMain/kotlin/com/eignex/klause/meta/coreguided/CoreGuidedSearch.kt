package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.PreparingSatisfaction
import com.eignex.klause.backtrack.ResumableSatisfaction
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SlicePreparation
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.presolve.SeparableObjectiveView
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.solver.resources.RootWorkMeter
import com.eignex.klause.stats.CoreGuidedStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.earlierDeadline
import com.eignex.klause.util.lifetimeCancellation
import com.eignex.klause.util.lowerBoundDouble
import com.eignex.klause.util.withLifetime
import com.eignex.klause.util.workScheduled
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import kotlin.math.abs
import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeMark
import kotlin.time.TimeSource

// OLL soft cardinality constraints (A. Morgado, C. Dodaro and J. Marques-Silva, "Core-Guided MaxSAT with Soft
// Cardinality Constraints", CP 2014, https://doi.org/10.1007/978-3-319-10428-7_41) with incremental clausal
// totalizers, weight stratification, persistent incremental SAT reuse across disjoint cores and strata, and
// soft-literal hardening (`weight >= UB - LB`).
//
// An integer cost `c·x` is a sum of soft threshold literals `[x ≥ v]` (`[x ≤ v]` when `c < 0`), one per gap between
// consecutive root values, weighted by `|c|` times the gap. Only the first unspent threshold per column exists.
internal class CoreGuidedSearch(
    private val base: BakedProblem,
    private val objective: LinearObjective,
    private val params: BacktrackParams,
    private val lpSolveContext: LpSolveContext,
    private val stratify: Boolean = true,
    private val maximumWork: Long? = null,
    private val maximumMillis: Long? = null,
    private val timeSource: TimeSource.WithComparableMarks = TimeSource.Monotonic,
    private val coreRefinement: CoreRefinementMode = CoreRefinementMode.AUTO,
    continueProductive: Boolean = false,
    retainQueryLearning: Boolean = true,
    private val nativeWatchProjection: PropagationProblem? = null,
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
) : ResumableSearch,
    ReseedGuard,
    SlicePreparation {
    private val opened = timeSource.markNow()
    private var activeTime = Duration.ZERO
    private var activeSlice: TimeMark? = null
    private val continuation = if (continueProductive && (maximumMillis != null || maximumWork != null)) {
        CoreGuidedContinuation(maximumMillis, maximumWork)
    } else {
        null
    }
    private val activeMillisLimit: Long? get() = continuation?.maximumMillis ?: maximumMillis
    private val activeWorkLimit: Long? get() = continuation?.maximumWork ?: maximumWork
    private var continuationCaller: ExecutionControl = ExecutionControl.Never
    private val lifetime = params.cancellation.lifetimeCancellation()
    private val scalarBoundsExact = scalarProofs(base, objective)
    private val queryClauseExchange: ClauseExchange? =
        params.clauseExchange?.takeIf { params.assumptions.deductions.isEmpty }?.let { delegate ->
            object : ClauseExchange {
                private fun scope(session: PropagationSession) {
                    session.exportBoolVarLimit = base.numBoolVars
                    session.skipPermanentExports = true
                    if (hardenedCoreInstalled) session.withholdsExports = true
                }

                override fun onRestart(session: PropagationSession) {
                    scope(session)
                    delegate.onRestart(session)
                }

                override fun onSearchStart(session: PropagationSession) {
                    scope(session)
                    delegate.onSearchStart(session)
                }

                override fun onSearchEnd(session: PropagationSession) {
                    scope(session)
                    delegate.onSearchEnd(session)
                }

                override fun onSearchPause(session: PropagationSession) {
                    scope(session)
                    delegate.onSearchPause(session)
                }

                override fun onSearchClose(session: PropagationSession) {
                    scope(session)
                    delegate.onSearchClose(session)
                }

                // Inner queries run under soft/hardened assumptions, so global nogoods are not unconditioned.
                override fun publishGlobal(clause: SharedClause) = Unit
            }
        }
    private val retainedClauseLimit = minOf(
        params.maxLearnedClauses ?: CORE_QUERY_LEARNING_MAX_CLAUSES,
        CORE_QUERY_LEARNING_MAX_CLAUSES,
    )
    private val queryLearning = if (retainQueryLearning && base.numIntVars == 0 &&
        !base.hasSymmetryBreaking && params.componentFactory == null && params.lpConfig == null &&
        params.lpPlan.hasDefaultNumericalSettings() && params.integerRowLearning != true &&
        retainedClauseLimit > 0
    ) CoreQueryLearning(retainedClauseLimit) else null
    private val canRebindSat = params.nativeSat != false && params.componentFactory == null &&
        params.lpConfig == null && params.assumptions.deductions.isEmpty &&
        params.maxDecisions == Long.MAX_VALUE && params.maxInstructions == null
    private var factors = ArrayList<Factor>().apply {
        addAll(base.factors)
        (base.rootDeductions as? PropagationResult.Implied)?.forEachBool { id, value ->
            add(Clause(intArrayOf(Lit.make(id, value))))
        }
    }
    private val initialFactorCount = factors.size
    private var weights = MutableIntObjectMap<BigInt>()
    private var weightOrder = IntArrayList()
    private var weightPeak = 0
    private var tails = HashMap<Int, Tail>()
    private var nextBool = base.numBoolVars
    private var costs = objective
    private var costsPrepared = false
    private var objectivePrepared = false
    private val objectiveTerms get() = costs.boolWeightValues.size + costs.intCoefficientValues.size
    private var initialIndex = 0
    private var initialMaxWeight: BigInt? = null
    private var lower = cheapest(base, objective)
    private var threshold: BigInt? = null
    private var query: ResumableSolve? = null
    private var queryRebindable = false
    private var queryNeedsRebind = false
    private var queryStartNodes = 0.0
    private var queryStartPropWork = 0L
    private var queryModel: BakedProblem? = null
    private var queryPins: Assumptions? = null
    private var resumableOpening = false
    private var objectivePreparation: Iterator<Unit>? = null
    private var costsPreparation: SeparableObjectiveView.Preparer? = null
    private var flushPreparation: Iterator<Unit>? = null
    private var queryPreparation: Iterator<Unit>? = null
    private var transitionPreparation: Iterator<Unit>? = null
    private var preparationToken: ExecutionControl = ExecutionControl.Never
    private var outerToken: ExecutionControl = ExecutionControl.Never
    private val queryStop = cancelledWhen({ outerToken.deadline() }, { outerToken.workScheduled() }) {
        outerToken() || allowanceExhausted
    }
    private val coreProjection = if (params.componentFactory == null && params.lpConfig == null &&
        params.lpPlan.hasDefaultNumericalSettings()
    ) ExecutionControl { preparationToken() } else null

    // The delegate meters slice work; reading outer work constructs a live query-statistics snapshot.
    private var querySegment: ExecutionControl = ExecutionControl.Never
    private val querySlice = cancelledWhen({ querySegment.deadline() }, { querySegment.workScheduled() }) {
        querySegment()
    }
    private var preparationVisits = factors.size.toLong() + objectiveTerms
    internal val preparationWork: Long get() = preparationVisits
    internal var thresholdVisits = 0L
        private set
    internal var queryCount = 0L
        private set
    private var querySofts = IntArray(0)
    private var hasLowerStratum = false
    private var completedStats = SolveStats.EMPTY
    private var completedWork = 0L
    private var completedPropagation = 0L
    private var workDebt = 0L
    private var best: Sample? = null
    private var candidate: Sample? = null
    private var bestValue: BigFraction? = null
    private var terminal: MinimizeResult? = null
    private var closed = false
    private val pendingCores = ArrayList<PendingCore>()
    private val spentTails = ArrayList<Tail>()
    private val excludedInRound = IntHashSet()
    private val hardenedLiterals = IntArrayList()
    private var hardenedAssumptions: Assumptions = Assumptions.None
    private var hardenedDirty = false
    private var hardenedFloor: BigFraction? = null
    private var hardenedCoreInstalled = false
    private var coreWeight = BIG_ZERO
    private var completedCores = 0L
    private var largestCore = 0
    private var installedPremises = 0L
    private var refinementProbes = 0L
    private var refinementRemoved = 0L
    private var refinementWork = 0L

    private class PendingCore(val literals: IntArray, val weight: BigInt, val conditionedOnHardening: Boolean)

    private sealed interface Tail

    private class ThresholdTail(val totalizer: IncrementalTotalizer, val minimum: Int, val weight: BigInt) : Tail

    private class FrontierTail(val variable: Int, val coefficient: Long, val reached: Long) : Tail

    init {
        require(maximumWork == null || maximumWork >= 0L) { "core work limit must be nonnegative" }
        require(maximumMillis == null || maximumMillis >= 0L) { "core time limit must be nonnegative" }
        require(admits(base, objective)) { "core-guided search needs a finite Boolean or integer objective" }
        activeTime = opened.elapsedNow()
    }

    internal val lowerBound: BigFraction get() = BigFraction.ofInteger(lower)
    override val isDone: Boolean get() = terminal != null
    override val stats: SolveStats get() {
        val current = completedStats.mergedWith(query?.stats ?: SolveStats.EMPTY)
        return current.copy(
            search = current.search.copy(learning = current.search.learning +
                mapOf("coreQueryPreparationWork" to preparationVisits, "coreQueryCount" to queryCount,
                    "coreInstalledPremises" to installedPremises,
                    "corePropagationProbes" to refinementProbes, "corePropagationPremisesRemoved" to refinementRemoved,
                    "corePropagationProbeWork" to refinementWork) +
                (queryLearning?.statistics() ?: emptyMap())),
            coreGuided = CoreGuidedStats(completedCores, largestCore, lower, activeWorkLimit, activeMillisLimit,
                continuation?.grants ?: 0L),
        )
    }
    override val work: Long get() {
        val live = when (val handle = query) {
            is PreparingSatisfaction -> handle.propagationWork
            is ResumableSatisfaction -> handle.propagationWork
            else -> 0L
        }
        val carried = (completedPropagation % PROPAGATION_WORK_PER_NODE + live % PROPAGATION_WORK_PER_NODE +
            preparationVisits % PROPAGATION_WORK_PER_NODE) / PROPAGATION_WORK_PER_NODE
        return saturatedAdd(saturatedAdd(completedWork, query?.work ?: 0L),
            saturatedAdd(preparationVisits / PROPAGATION_WORK_PER_NODE, carried))
    }
    private val allowanceExhausted: Boolean get() = activeWorkLimit?.let { work >= it } == true ||
        (!lifetime.workScheduled() &&
            activeMillisLimit?.let { activeTime + (activeSlice?.elapsedNow() ?: Duration.ZERO) >= it.milliseconds } ==
            true)
    override val initialWork: Long = work
    override val canReseed: Boolean get() = false

    override var slicePreparationOnly: Boolean = false
        private set
    private var sliceSearched = false

    // A disjoint query can be deep in its tree while earlier cores wait for relaxation.
    override val preparationPending: Boolean
        get() = !closed && candidate == null && (transitionPreparation != null || flushPreparation != null ||
            queryPreparation != null || queryNeedsRebind || query?.preparationPending != false)

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        slicePreparationOnly = false
        terminal?.let { return it }
        check(!closed) { "search is closed" }
        val token = lifetime or global
        if (token()) {
            slicePreparationOnly = preparationPending
            return null
        }
        continuationCaller = global
        fundContinuation()
        if (base.rootDeductions is PropagationResult.Unsat) {
            return finish(MinimizeResult.Infeasible(stats = stats))
        }
        if (allowanceExhausted) return finish(stopped(TerminationReason.BudgetExhausted))
        val workOnly = token.workScheduled() || sliceMillis == Long.MAX_VALUE
        val remainingMillis = if (workOnly) Long.MAX_VALUE else activeMillisLimit?.let {
            val remaining = (it.milliseconds - activeTime).inWholeMilliseconds
            if (remaining <= 0L) return finish(stopped(TerminationReason.BudgetExhausted))
            remaining
        } ?: sliceMillis
        val sliceDuration = if (workOnly) Duration.INFINITE else minOf(sliceMillis, remainingMillis).milliseconds
        val start = work
        val repaid = if (sliceNodes < 0L) 0L else minOf(workDebt, sliceNodes)
        workDebt -= repaid
        val offered = if (sliceNodes < 0L) -1L else sliceNodes - repaid
        val remainingWork = activeWorkLimit?.let { (it - work).coerceAtLeast(0L) }
        val allowance = if (remainingWork == null) offered else if (offered < 0L) remainingWork
        else minOf(offered, remainingWork)
        if (allowance == 0L) {
            slicePreparationOnly = preparationPending
            return null
        }
        val startedPreparing = preparationPending
        sliceSearched = false
        val sliceStart = timeSource.markNow()
        val deadline = if (workOnly || sliceDuration.isInfinite()) null else sliceStart + sliceDuration
        val segment = object : ExecutionControl() {
            override val workScheduled: Boolean get() = token.workScheduled()
            override fun isCancelled(): Boolean = deadline != null && deadline.hasPassedNow()
            override fun deadline() = deadline
        }
        val preparation = object : ExecutionControl() {
            override val workScheduled: Boolean get() = token.workScheduled()
            private val meter = object : RootWorkMeter {
                override fun construction(entries: Long) = charge(entries)
                override fun propagation(units: Long) = charge(units)
                override fun charge(units: Long) = recordPreparation(units)
            }
            override fun isCancelled(): Boolean = token() || segment() || allowanceExhausted ||
                (allowance >= 0L && work - start >= allowance)
            override fun deadline() = earlierDeadline(token.deadline(), deadline)
            override val accounting: RootWorkMeter get() = meter
        }
        activeSlice = sliceStart
        preparationToken = preparation
        outerToken = token
        try {
            return advance(token, preparation, segment, start, allowance, onIncumbent)
        } finally {
            slicePreparationOnly = startedPreparing && !sliceSearched && terminal == null
            activeTime += checkNotNull(activeSlice).elapsedNow()
            activeSlice = null
            preparationToken = ExecutionControl.Never
            outerToken = ExecutionControl.Never
            if (offered >= 0L) workDebt = saturatedAdd(workDebt, (work - start - offered).coerceAtLeast(0L))
        }
    }

    private fun advance(
        token: ExecutionControl,
        preparation: ExecutionControl,
        segment: ExecutionControl,
        start: Long,
        allowance: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val deadline = segment.deadline()
        while (!preparation()) {
            terminal?.let { return it }
            if (!costsPrepared) {
                val preparer = costsPreparation ?: SeparableObjectiveView.prepare(base, objective)
                    .also { costsPreparation = it }
                if (!preparer.advance(preparation)) continue
                costsPrepared = true
                costsPreparation = null
                preparer.result?.let {
                    costs = it.objective
                    lower = cheapest(base, costs)
                }
                if (preparation()) continue
            }
            if (!objectivePrepared) {
                val builder = objectivePreparation ?: prepareObjective().also { objectivePreparation = it }
                if (!advancePreparation(builder, preparation)) continue
                objectivePreparation = null
            }
            transitionPreparation?.let { builder ->
                if (advancePreparation(builder, preparation)) transitionPreparation = null
            }
            if (transitionPreparation != null || terminal != null) continue
            if (candidate != null) {
                sliceSearched = true
                publishCandidate(onIncumbent)?.let { return it }
                continue
            }
            if (token() || segment()) return null
            val incumbent = best
            if (incumbent != null && bestValue == lowerBound) {
                return finish(MinimizeResult.Optimal(incumbent, requireNotNull(bestValue).toDouble(), stats))
            }
            if (externalBoundClosed()) {
                publishLowerBound()
                return finish(stopped(TerminationReason.SearchExhausted))
            }
            flushPreparation?.let { builder ->
                if (!advancePreparation(builder, preparation)) continue
                flushPreparation = null
            }
            if (allowance >= 0L && work - start >= allowance) {
                return stopIfExhausted()
            }
            if (queryPins == null || queryPreparation != null) {
                val builder = queryPreparation ?: prepareQuery().also { queryPreparation = it }
                if (!advancePreparation(builder, preparation)) continue
                queryPreparation = null
                // Flushing may have been queued when no unexcluded softs remained in the disjoint round.
                if (flushPreparation != null || terminal != null) continue
            }
            if (preparation()) continue
            val handle = query ?: try {
                openQuery(preparation.withLifetime(lifetime)).also { query = it }
            } catch (_: SearchInitializationCancelled) {
                return stopIfExhausted()
            }
            if (preparation()) continue
            val traversalToken = token or ExecutionControl { allowanceExhausted }
            if (queryRebindable && queryNeedsRebind) {
                val rebindable = handle as ResumableSatisfaction
                queryStartNodes = rebindable.stats.search.nodes.sum
                queryStartPropWork = rebindable.propagationWork
                if (!rebindable.rebind(requireNotNull(queryPins), traversalToken.withLifetime(lifetime))) {
                    return stopIfExhausted()
                }
                queryNeedsRebind = false
                queryCount = saturatedAdd(queryCount, 1L)
                if (!traversalToken() && preparation()) continue
            }
            val remaining = if (allowance < 0L) -1L else (allowance - (work - start)).coerceAtLeast(0L)
            val millis = deadline?.let { (-it.elapsedNow()).inWholeMilliseconds.coerceAtLeast(0L) }
                ?: Long.MAX_VALUE
            // A disjoint witness can guide the next weight stratum. In the last stratum only a root
            // conflict is worth collecting before branching with all the pending costs represented.
            val rootOnly = queryRebindable && pendingCores.isNotEmpty() && !hasLowerStratum
            // Opening, rebinding and extending a persistent session have no resumable cursor. Only traversal
            // sees the local clock. The containing stop stays live and later slices repay atomic overspend.
            querySegment = segment
            val result = try {
                handle.runSlice(traversalToken.withLifetime(lifetime), millis, if (rootOnly) 0L else remaining)
            } catch (failure: SearchInitializationCancelled) {
                handle.close()
                recordPreparation(1L)
                settleQuery(failure.stats, failure.work)
                resumableOpening = true
                queryPreparation = prepareQueryConstruction()
                return stopIfExhausted()
            } finally {
                querySegment = ExecutionControl.Never
            }
            if ((handle as? SlicePreparation)?.slicePreparationOnly != true) sliceSearched = true
            if (result == null) {
                if (rootOnly) {
                    scheduleRelaxation()
                    continue
                }
                return stopIfExhausted()
            }
            val decisions = saturatedAdd(
                completedStats.search.nodes.sum.toLong(),
                handle.stats.search.nodes.sum.toLong(),
            )
            val quotaExhausted = params.nodeBudget?.allowance?.exhausted() == true || decisions >= params.decisionLimit
            val outerTimedOut = token.deadline()?.hasPassedNow() == true
            val outerStopped = token() || outerTimedOut
            val sliceTimeBounded = segment() || millis < Long.MAX_VALUE
            val sliceWorkBounded = allowance >= 0L && (work - start >= allowance || remaining == 0L)
            val paused = result is SolveResult.Unknown &&
                !outerStopped && !quotaExhausted &&
                isLocalSlicePause(result.reason, sliceTimeBounded, sliceWorkBounded)
            val zeroDecisionQuery = result.stats.search.nodes.sum == queryStartNodes
            val queryPropWork = if (queryRebindable) {
                ((handle as ResumableSatisfaction).propagationWork - queryStartPropWork).coerceAtLeast(0L)
            } else {
                result.stats.search.propagationWork.sum.toLong().coerceAtLeast(0L)
            }
            val refutationModel = if (result is SolveResult.Unsat &&
                coreRefinement == CoreRefinementMode.AUTO && zeroDecisionQuery
            ) queryModel else null
            if (paused) {
                if (queryRebindable) {
                    queryNeedsRebind = true
                } else {
                    finishQuery(keepModel = true)
                }
                return stopIfExhausted()
            }
            val keepRebindable = queryRebindable && result !is SolveResult.Unknown
            if (!keepRebindable) finishQuery(keepModel = false)
            when (result) {
                is SolveResult.Unknown -> return finish(
                    stopped(terminalUnknownReason(result.reason, outerTimedOut, outerStopped, quotaExhausted)),
                )

                is SolveResult.Sat -> {
                    candidate = Sample(
                        BooleanArray(base.numBoolVars) { result.assignment.boolValue(it) },
                        result.assignment.ints,
                    )
                }

                is SolveResult.Unsat -> {
                    val activeHandle = if (keepRebindable && coreRefinement == CoreRefinementMode.AUTO) {
                        query as ResumableSatisfaction
                    } else {
                        null
                    }
                    transitionPreparation = prepareCore(
                        result.assumptionCore, refutationModel, activeHandle,
                        zeroDecisionQuery, queryPropWork, keepRebindable,
                    )
                }
            }
        }
        return stopIfExhausted()
    }

    private fun publishCandidate(onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult? {
        val sample = requireNotNull(candidate)
        candidate = null
        val value = objective.evaluateExact(sample)
        if (bestValue == null || value < requireNotNull(bestValue)) {
            best = sample
            bestValue = value
            val display = value.toDouble()
            params.improvedSolutionSink?.invoke(sample, display)
            onIncumbent(
                MinimizeResult.BestFound(sample, display, TerminationReason.BudgetExhausted)
                    .withSourceSemantics(base.semantics),
            )
        }
        if (value == lowerBound) return finish(MinimizeResult.Optimal(sample, value.toDouble(), stats))
        if (pendingCores.isNotEmpty() || spentTails.isNotEmpty()) {
            scheduleRelaxation()
            return null
        }
        val current = requireNotNull(threshold)
        queryPins = null
        queryPreparation = sequence {
            hardenSofts()
            val nextBelow = maximumWeight(current)
            if (nextBelow == null) {
                check(!hardenedLiterals.isEmpty()) { "core objective identity differs from source objective" }
                threshold = BIG_ONE
            } else {
                threshold = nextStratifiedThreshold(current, nextBelow)
            }
            yieldAll(prepareQuery())
        }.iterator()
        return null
    }

    private fun nextStratifiedThreshold(current: BigInt, maxBelow: BigInt): BigInt {
        val halved = current / bigIntOf(CORE_STRATIFY_STEP_DIVISOR)
        val stepped = if (halved > BIG_ONE) halved else BIG_ONE
        return if (maxBelow < stepped) maxBelow else stepped
    }

    private fun prepareCore(
        assumptions: Assumptions?,
        model: BakedProblem?,
        activeHandle: ResumableSatisfaction?,
        zeroDecisionQuery: Boolean,
        queryPropWork: Long,
        keepRebindable: Boolean,
    ): Iterator<Unit> = sequence {
        val projected = IntArrayList()
        for (literal in querySofts) {
            recordPreparation(1L)
            if (assumptions == null ||
                assumptions.boolValueOrNull(Lit.variable(literal)) == !Lit.isPositive(literal)
            ) projected.add(literal)
            yield(Unit)
        }
        querySofts = IntArray(0)
        recordPreparation(projected.size.toLong())
        val original = projected.toIntArray()
        if (preparationToken()) yield(Unit)
        val selected = when {
            lifetime() || original.size < CORE_REFINEMENT_MIN_LITERALS -> original
            activeHandle != null -> with(CoreRefinement) {
                val baseBudget = maxOf(
                    CORE_REFINEMENT_SESSION_BASE_WORK,
                    original.size.toLong() * CORE_REFINEMENT_SESSION_PER_LITERAL_WORK,
                )
                val funded = if (zeroDecisionQuery) {
                    if (queryPropWork > Long.MAX_VALUE / CORE_REFINEMENT_ZERO_DECISION_WORK_MULTIPLIER) {
                        Long.MAX_VALUE
                    } else {
                        queryPropWork * CORE_REFINEMENT_ZERO_DECISION_WORK_MULTIPLIER
                    }
                } else {
                    queryPropWork / CORE_REFINEMENT_WORK_DIVISOR
                }
                refineSession(
                    original = original,
                    zeroDecisionCore = zeroDecisionQuery,
                    context = CoreRefinement.SessionProbeContext(
                        handle = activeHandle,
                        weightOf = { requireNotNull(weights[it]) },
                        baseHard = baseHardPins(),
                        workBudget = maxOf(baseBudget, funded),
                        cancellation = queryStop,
                        onProbe = { refinementProbes++ },
                        chargeOverhead = ::recordRefinement,
                        recordProbeWork = { refinementWork = saturatedAdd(refinementWork, it) },
                    ),
                )
            }
            model != null -> {
                // Removing a cheaper member can increase the exact payment for this core.
                recordPreparation(original.size.toLong())
                val candidates = original.sortedWith { first, second ->
                    requireNotNull(weights[first]).compareTo(requireNotNull(weights[second]))
                }.toIntArray()
                val workLimit = maxOf(CORE_AUTO_REFINEMENT_WORK_LIMIT, queryPropWork / CORE_REFINEMENT_WORK_DIVISOR)
                CoreRefinement.refine(
                    model, original, baseHardPins(), preparationToken, candidates,
                    workLimit = workLimit, onProbe = { refinementProbes++ }, charge = ::recordRefinement,
                )
            }
            else -> original
        }
        yield(Unit)
        if (selected.isEmpty()) {
            val floor = hardenedFloor
            if (floor == null) {
                finish(MinimizeResult.Infeasible(stats = stats))
            } else {
                // Every feasible point violates a hardened literal and therefore costs at least `floor`.
                val integerFloor = floor.ceilInteger()
                if (integerFloor > lower) {
                    lower = integerFloor
                    completedCores++
                }
                publishLowerBound()
                val incumbent = best
                val incumbentValue = bestValue
                if (incumbent != null && incumbentValue != null && incumbentValue <= lowerBound) {
                    finish(MinimizeResult.Optimal(incumbent, incumbentValue.toDouble(), stats))
                } else {
                    finish(stopped(TerminationReason.SearchExhausted))
                }
            }
            return@sequence
        }
        var minimum = requireNotNull(weights[selected[0]])
        for (literal in selected) {
            recordPreparation(1L)
            val weight = requireNotNull(weights[literal])
            if (weight < minimum) minimum = weight
            yield(Unit)
        }
        recordPreparation(selected.size.toLong())
        coreWeight = minimum
        refinementRemoved += original.size - selected.size
        queryLearning?.retireCore(selected, ::recordPreparation)
        lower += coreWeight
        completedCores++
        installedPremises = saturatedAdd(installedPremises, selected.size.toLong())
        largestCore = maxOf(largestCore, selected.size)
        for (literal in selected) {
            recordPreparation(1L)
            val residual = requireNotNull(weights[literal]) - coreWeight
            if (residual == BIG_ZERO) {
                weights.remove(literal)
                tails.remove(literal)?.let { spentTails.add(it) }
            } else {
                weights.put(literal, residual)
            }
            yield(Unit)
        }
        pendingCores.add(PendingCore(selected, coreWeight, conditionedOnHardening = !hardenedLiterals.isEmpty()))
        publishLowerBound()
        fundContinuation()
        hardenSofts()
        queryPins = null
        if (keepRebindable && hasMoreDisjointSofts(selected)) {
            for (literal in selected) excludedInRound.add(literal)
        } else {
            scheduleRelaxation()
        }
    }.iterator()

    private fun scheduleRelaxation() {
        if (!canExtendActiveQuery()) finishQuery()
        flushPreparation = flushPendingCores()
        queryPins = null
    }

    private fun canExtendActiveQuery(): Boolean =
        queryRebindable && (query as? ResumableSatisfaction)?.canAddIncrementalClauses == true

    private suspend fun SequenceScope<Unit>.hasMoreDisjointSofts(justExtracted: IntArray): Boolean {
        val currentThreshold = threshold ?: BIG_ZERO
        for (literal in justExtracted) excludedInRound.add(literal)
        var remaining = false
        for (index in 0 until weightOrder.size) {
            recordPreparation(1L)
            val literal = weightOrder[index]
            val weight = weights[literal]
            if (weight != null && weight >= currentThreshold && !excludedInRound.contains(literal)) {
                remaining = true
                break
            }
            yield(Unit)
        }
        for (literal in justExtracted) excludedInRound.remove(literal)
        return remaining
    }

    private fun flushPendingCores(): Iterator<Unit> = sequence {
        val coresToRelax = pendingCores.toList()
        pendingCores.clear()
        val tailsToExpand = spentTails.toList()
        spentTails.clear()
        excludedInRound.clear()
        val extending = canExtendActiveQuery()
        val firstNewFactor = factors.size
        for (pending in coresToRelax) {
            if (pending.conditionedOnHardening) hardenedCoreInstalled = true
            factors.add(Clause(pending.literals))
            recordPreparation(1L + pending.literals.size)
            if (pending.literals.size > 1) {
                val totalizer = IncrementalTotalizer(
                    pending.literals,
                    allocateBool = { nextBool++ },
                    addClause = { lits ->
                        factors.add(Clause(lits))
                        recordPreparation(1L + lits.size)
                    },
                )
                val lit = with(totalizer) { extendTo(2) }
                addWeight(lit, pending.weight)
                if (2 < totalizer.size) tails[lit] = ThresholdTail(totalizer, 3, pending.weight)
            }
            yield(Unit)
        }
        for (tail in tailsToExpand) {
            when (tail) {
                is ThresholdTail -> {
                    val lit = with(tail.totalizer) { extendTo(tail.minimum) }
                    addWeight(lit, tail.weight)
                    if (tail.minimum < tail.totalizer.size) {
                        tails[lit] = ThresholdTail(tail.totalizer, tail.minimum + 1, tail.weight)
                    }
                }
                is FrontierTail -> appendFrontier(tail.variable, tail.coefficient, tail.reached)
            }
            yield(Unit)
        }
        if (extending && canExtendActiveQuery()) {
            val rebindable = query as ResumableSatisfaction
            if (hardenedCoreInstalled) rebindable.withholdClauseExports()
            val stop = queryStop.withLifetime(lifetime)
            var extended = rebindable.prepareIncrementalExtension(nextBool, stop)
            if (extended) {
                for (index in firstNewFactor until factors.size) {
                    val clause = (factors[index] as Clause).literals
                    if (!rebindable.addIncrementalClause(clause, stop)) {
                        extended = false
                        break
                    }
                    yield(Unit)
                }
            }
            if (extended) {
                queryNeedsRebind = true
            } else {
                finishQuery()
            }
        }
        hardenSofts()
        val current = threshold ?: coreWeight
        val maximum = maximumWeight()
        threshold = when {
            maximum == null -> BIG_ONE
            current < maximum -> current
            else -> maximum
        }
    }.iterator()

    private fun fundContinuation() {
        val budget = continuation ?: return
        if (continuationCaller()) return
        val incumbent = bestValue?.toDouble() ?: params.objectiveBoundSupplier?.invoke()
        if (continuationCaller.workScheduled() || lifetime.workScheduled() || activeWorkLimit != null) {
            budget.fundWork(completedCores, lower, coreWeight, incumbent, work)
        } else {
            val remaining = continuationCaller.deadline()?.let { -it.elapsedNow() }?.takeIf { it.isFinite() }
                ?.inWholeMilliseconds?.coerceAtLeast(0L)
            budget.fund(completedCores, lower, coreWeight, incumbent,
                (activeTime + (activeSlice?.elapsedNow() ?: Duration.ZERO)).inWholeMilliseconds, remaining)
        }
    }

    private fun effectiveUpperBound(): BigFraction? {
        var upper = bestValue
        if (scalarBoundsExact) {
            val external = params.objectiveBoundSupplier?.invoke()?.takeIf { it.isFinite() }
                ?.let(BigFraction::ofDouble)
            if (external != null && (upper == null || external < upper)) upper = external
        }
        return upper
    }

    private suspend fun SequenceScope<Unit>.hardenSofts() {
        val upper = effectiveUpperBound() ?: return
        val upperCeil = upper.ceilInteger()
        val minWeight = upperCeil - lower
        if (minWeight <= BIG_ZERO) return
        for (index in 0 until weightOrder.size) {
            recordPreparation(1L)
            val literal = weightOrder[index]
            val weight = weights[literal]
            if (weight != null && weight >= minWeight) {
                weights.remove(literal)
                tails.remove(literal)
                excludedInRound.remove(literal)
                hardenedLiterals.add(literal)
                hardenedDirty = true
                val prev = hardenedFloor
                if (prev == null || upper < prev) hardenedFloor = upper
                recordPreparation(1L)
            }
            yield(Unit)
        }
    }

    private fun baseHardPins(): Assumptions {
        if (hardenedLiterals.isEmpty()) return params.assumptions
        if (hardenedDirty) {
            hardenedDirty = false
            hardenedAssumptions = softAssumptionsOf(hardenedLiterals.toIntArray())
        }
        return params.assumptions.mergedWith(hardenedAssumptions)
    }

    private fun prepareObjective(): Iterator<Unit> = sequence {
        while (initialIndex < objectiveTerms) {
            val id = initialIndex++
            recordPreparation(1L)
            yield(Unit)
            if (id >= costs.boolWeightValues.size) {
                val variable = id - costs.boolWeightValues.size
                val coefficient = costs.intCoefficientValues[variable]
                if (coefficient == 0L) continue
                val domain = base.rootIntDomain(variable)
                appendFrontier(variable, coefficient, if (coefficient > 0L) domain.min else domain.max)
                continue
            }
            val weight = costs.boolWeightValues[id]
            if (weight == 0L) continue
            val exact = bigIntOf(weight).abs()
            val preferred = Lit.make(id, weight < 0L)
            val violation = if (params.assumptions.isFrozenBool(id)) {
                // Private assumptions must not overwrite a caller's source pin.
                val selector = nextBool++
                factors.add(Clause(intArrayOf(preferred, Lit.make(selector, true))))
                factors.add(Clause(intArrayOf(Lit.negate(preferred), Lit.make(selector, false))))
                recordPreparation(6L)
                Lit.make(selector, true)
            } else Lit.negate(preferred)
            addWeight(violation, exact)
        }
        threshold = if (stratify) initialMaxWeight ?: BIG_ONE else BIG_ONE
        objectivePrepared = true
    }.iterator()

    private fun appendFrontier(variable: Int, coefficient: Long, reached: Long) {
        val domain = base.rootIntDomain(variable)
        val ascending = coefficient > 0L
        if (if (ascending) reached >= domain.max else reached <= domain.min) return
        val next = if (ascending) domain.higher(reached) else domain.lower(reached)
        val selector = nextBool++
        val op = if (ascending) LinearOp.GE else LinearOp.LE
        val literal = Lit.make(selector, true)
        factors.add(Linear.reified(literal, longArrayOf(1), intArrayOf(variable), op, next))
        addWeight(literal, bigIntOf(coefficient).abs() * (bigIntOf(next) - bigIntOf(reached)).abs())
        tails[literal] = FrontierTail(variable, coefficient, next)
        recordPreparation(3L)
    }

    private fun addWeight(literal: Int, weight: BigInt) {
        weightOrder.add(literal)
        weights.put(literal, weight)
        weightPeak = maxOf(weightPeak, weights.size)
        val prev = initialMaxWeight
        if (!objectivePrepared && (prev == null || weight > prev)) initialMaxWeight = weight
    }

    private suspend fun SequenceScope<Unit>.maximumWeight(below: BigInt? = null): BigInt? {
        var maximum: BigInt? = null
        var live = 0
        // Keep insertion order for cores and retire spent slots in the same scan that finds the frontier.
        for (index in 0 until weightOrder.size) {
            recordPreparation(1L)
            val literal = weightOrder[index]
            val weight = weights[literal]
            if (weight != null) {
                weightOrder[live++] = literal
                thresholdVisits = saturatedAdd(thresholdVisits, 1L)
                if ((below == null || weight < below) && (maximum == null || weight > maximum)) maximum = weight
            }
            yield(Unit)
        }
        weightOrder.truncateTo(live)
        if (live < weightPeak - live) {
            val retained = MutableIntObjectMap<BigInt>(live)
            for (index in 0 until live) {
                val literal = weightOrder[index]
                retained.put(literal, weights.getValue(literal))
                recordPreparation(1L)
                yield(Unit)
            }
            // Return the spent frontier's capacity before opening the augmented query.
            weights = retained
            weightPeak = live
            recordPreparation(live.toLong())
            weightOrder.trim()
        }
        return maximum
    }

    private fun advancePreparation(builder: Iterator<Unit>, token: ExecutionControl): Boolean {
        while (!token()) {
            if (!builder.hasNext()) return true
            builder.next()
        }
        return false
    }

    private fun prepareQuery(): Iterator<Unit> = sequence {
        val literals = IntArrayList()
        var live = 0
        val currentThreshold = threshold ?: BIG_ZERO
        hasLowerStratum = false
        for (index in 0 until weightOrder.size) {
            val literal = weightOrder[index]
            val weight = weights[literal]
            recordPreparation(1L)
            if (weight == null) {
                yield(Unit)
                continue
            }
            weightOrder[live++] = literal
            thresholdVisits = saturatedAdd(thresholdVisits, 1L)
            if (weight < currentThreshold) {
                hasLowerStratum = true
            } else if (!excludedInRound.contains(literal)) {
                literals.add(literal)
                recordPreparation(1L)
            }
            yield(Unit)
        }
        weightOrder.truncateTo(live)
        if (literals.isEmpty() && pendingCores.isNotEmpty() && (!hasLowerStratum || best != null)) {
            scheduleRelaxation()
            return@sequence
        }
        val baseHard = baseHardPins()
        recordPreparation(2L * literals.size + baseHard.numBools + baseHard.numInts)
        querySofts = literals.toIntArray()
        val keys = querySofts.sortedArray()
        val values = BooleanArray(keys.size)
        for (index in keys.indices) {
            val literal = keys[index]
            keys[index] = Lit.variable(literal)
            values[index] = !Lit.isPositive(literal)
            yield(Unit)
        }
        queryPins = baseHard.mergedWith(Assumptions(keys, values, emptyIntArray(), emptyLongArray()))
        if (query != null && queryRebindable) {
            queryNeedsRebind = true
        } else {
            yieldAll(prepareQueryConstruction())
        }
    }.iterator()

    private fun prepareQueryConstruction(): Iterator<Unit> = sequence {
        recordPreparation(nextBool.toLong() + base.numIntVars)
        yield(Unit)
        for (factor in factors) {
            recordPreparation(1L + factor.structuralKeyWeight)
            yield(Unit)
        }
    }.iterator()

    private fun openQuery(token: ExecutionControl): ResumableSolve {
        val baked = queryModel ?: bakeQuery().also { queryModel = it }
        return try {
            val queryParams = params.copy(
                assumptions = requireNotNull(queryPins),
                cancellation = token,
                propagationCancelFloor = 0,
                maxDecisions = (params.decisionLimit - completedStats.search.nodes.sum.toLong()).coerceAtLeast(0L),
                clauseExchange = queryClauseExchange,
                cutExchange = null,
                objectiveBoundSupplier = null,
                sharedIncumbents = null,
            )
            val solver = BacktrackSolver(baked, lpSolveContext, nativeWatchProjection,
                tuning = backtrackTuning, lpTuning = lpTuning)
            val retained = queryLearning?.clauses.orEmpty()
            val capture = queryLearning?.let { learning ->
                { session: PropagationSession, refuted: Boolean ->
                    if (refuted || stratify) learning.complete(session, preparationToken, ::recordPreparation)
                }
            }
            val useNative = !resumableOpening && params.nativeSat != false && baked.isClausal()
            val rebind = useNative && canRebindSat
            val persistentNative = rebind &&
                (baked.projectionProviders == null || baked.projectionProviders === FactorProjectionProviders.Default)
            queryRebindable = rebind
            queryNeedsRebind = rebind
            queryStartNodes = 0.0
            queryStartPropWork = 0L
            if (useNative) {
                // Rebindable handles seed only permanent caller assumptions at root so soft and hardened
                // assumptions can be rebound across cores and strata without polluting level 0.
                val openParams = if (rebind) queryParams.copy(
                    assumptions = params.assumptions,
                    cancellation = queryStop.withAccounting(token).withLifetime(lifetime),
                ) else queryParams
                ResumableSatisfaction(solver, openParams, ownsWorkDebt = false, coreProjection = coreProjection,
                    rebindable = rebind, containingSlice = querySlice, retainedRootClauses = retained,
                    onCompletedQuery = if (persistentNative) null else capture)
            } else {
                PreparingSatisfaction(solver, queryParams.copy(nativeSat = false), coreProjection = coreProjection,
                    containingSlice = querySlice, retainedRootClauses = retained, onCompletedQuery = capture,
                    allowMixedClauseWatches = params.nativeSat != false,
                    nativeWatchProjection = nativeWatchProjection.takeIf { baked === base })
            }.also { if (!rebind) queryCount = saturatedAdd(queryCount, 1L) }
        } catch (failure: SearchInitializationCancelled) {
            settleQuery(failure.stats, failure.work)
            // A native opening is atomic; after a stop the retained general preparer guarantees progress.
            resumableOpening = true
            queryPreparation = prepareQueryConstruction()
            throw failure
        }
    }

    private fun bakeQuery(): BakedProblem {
        // Residual assumptions do not change the immutable source projection or its root deductions.
        if (nextBool == base.numBoolVars && factors.size == initialFactorCount) return base
        recordPreparation(factors.size.toLong() + base.numIntVars)
        return BakedProblem.fromAugmentedRoot(base, nextBool, factors.toTypedArray())
    }

    private fun recordPreparation(units: Long) {
        preparationVisits = saturatedAdd(preparationVisits, units)
    }

    private fun recordRefinement(units: Long) {
        recordPreparation(units)
        refinementWork = saturatedAdd(refinementWork, units)
    }

    private fun externalBoundClosed(): Boolean {
        val cutoff = params.objectiveBoundSupplier?.invoke() ?: return false
        if (!cutoff.isFinite()) return false
        val bound = BigFraction.ofDouble(cutoff) ?: return false
        return lowerBound >= bound
    }

    private fun publishLowerBound() {
        val value = lowerBound.lowerBoundDouble() ?: return
        params.objectiveLowerBoundSink?.invoke(value)
    }

    private fun finishQuery(keepModel: Boolean = false) {
        val handle = query ?: return
        handle.close()
        recordPreparation(1L)
        settleQuery(handle.stats, handle.work)
        queryStartNodes = 0.0
        queryStartPropWork = 0L
        if (!keepModel) {
            queryModel = null
            queryPins = null
            resumableOpening = false
        } else {
            queryPreparation = prepareQueryConstruction()
        }
    }

    private fun settleQuery(queryStats: SolveStats, queryWork: Long) {
        query = null
        queryRebindable = false
        queryNeedsRebind = false
        completedStats = completedStats.mergedWith(queryStats)
        val visits = queryStats.search.propagationWork.sum.toLong()
        val carried = (completedPropagation % PROPAGATION_WORK_PER_NODE + visits % PROPAGATION_WORK_PER_NODE) /
            PROPAGATION_WORK_PER_NODE
        completedPropagation = saturatedAdd(completedPropagation, visits)
        completedWork = saturatedAdd(completedWork, saturatedAdd(queryWork, carried))
    }

    private fun isLocalSlicePause(
        reason: TerminationReason,
        sliceTimeBounded: Boolean,
        sliceWorkBounded: Boolean,
    ): Boolean = when (reason) {
        TerminationReason.Cancelled, TerminationReason.Timeout -> sliceTimeBounded
        TerminationReason.BudgetExhausted -> sliceTimeBounded || sliceWorkBounded
        else -> false
    }

    private fun terminalUnknownReason(
        reason: TerminationReason,
        outerTimedOut: Boolean,
        outerStopped: Boolean,
        quotaExhausted: Boolean,
    ): TerminationReason {
        val stopLike = reason == TerminationReason.Timeout || reason == TerminationReason.Cancelled
        return when {
            outerTimedOut && stopLike -> TerminationReason.Timeout
            outerStopped && reason == TerminationReason.Timeout -> TerminationReason.Cancelled
            !outerStopped && (quotaExhausted || allowanceExhausted) && stopLike -> TerminationReason.BudgetExhausted
            else -> reason
        }
    }

    private fun stopped(reason: TerminationReason): MinimizeResult = best?.let {
        MinimizeResult.BestFound(it, requireNotNull(bestValue).toDouble(), reason, stats)
    } ?: MinimizeResult.Unknown(reason, stats)

    private fun stopIfExhausted(): MinimizeResult? =
        if (allowanceExhausted) finish(stopped(TerminationReason.BudgetExhausted)) else null

    private fun finish(result: MinimizeResult): MinimizeResult {
        val qualified = result.withSourceSemantics(base.semantics)
        terminal = qualified
        close()
        return qualified
    }

    override fun close() {
        if (closed) return
        finishQuery()
        queryModel = null
        queryPins = null
        objectivePreparation = null
        costsPreparation = null
        flushPreparation = null
        queryPreparation = null
        transitionPreparation = null
        queryLearning?.close(::recordPreparation)
        recordPreparation(
            tails.size.toLong() + weights.size + factors.size + pendingCores.size + spentTails.size +
                hardenedLiterals.size + querySofts.size,
        )
        tails = HashMap()
        weights = MutableIntObjectMap()
        weightOrder = IntArrayList()
        factors = ArrayList()
        pendingCores.clear()
        spentTails.clear()
        excludedInRound.clear()
        hardenedLiterals.clear()
        hardenedAssumptions = Assumptions.None
        hardenedDirty = false
        querySofts = IntArray(0)
        closed = true
    }

    companion object {
        fun scalarProofs(problem: BakedProblem, objective: LinearObjective): Boolean {
            if (objective.constant !in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) return false
            var remaining = MAX_EXACT_INTEGER - abs(objective.constant)
            for (weight in objective.boolWeightValues) {
                if (weight !in -remaining..remaining) return false
                remaining -= abs(weight)
            }
            if (objective.intCoefficientValues.isEmpty()) return true
            var magnitude = bigIntOf(MAX_EXACT_INTEGER - remaining)
            for (v in objective.intCoefficientValues.indices) {
                val coefficient = objective.intCoefficientValues[v]
                if (coefficient == 0L) continue
                if (v >= problem.numIntVars) return false
                val domain = problem.rootIntDomain(v)
                val low = bigIntOf(domain.min).abs()
                val high = bigIntOf(domain.max).abs()
                val extreme = if (low > high) low else high
                magnitude += bigIntOf(coefficient).abs() * extreme
            }
            return magnitude <= bigIntOf(MAX_EXACT_INTEGER)
        }

        fun eligible(problem: BakedProblem, objective: LinearObjective): Boolean =
            admits(problem, objective) && objective.intCoefficientValues.all { it == 0L }

        // Integer costs need closed source bounds, so no frontier walks toward an invented endpoint.
        fun admits(problem: BakedProblem, objective: LinearObjective): Boolean =
            problem.numRealVars == 0 && objective.boolWeightValues.size <= problem.numBoolVars &&
                objective.realCoefficientValues.all { it == 0.0 } &&
                objective.intCoefficientValues.indices.all { v ->
                    objective.intCoefficientValues[v] == 0L || exactColumn(problem, v)
                }

        private fun exactColumn(problem: BakedProblem, v: Int): Boolean = v < problem.numIntVars &&
            !problem.semantics.relaxesFeasibility && problem.intBounds.hasLower(v) && problem.intBounds.hasUpper(v)

        private fun cheapest(problem: BakedProblem, objective: LinearObjective): BigInt {
            var value = objective.boolWeightValues.fold(bigIntOf(objective.constant)) { total, weight ->
                if (weight < 0L) total + bigIntOf(weight) else total
            }
            for (v in objective.intCoefficientValues.indices) {
                val coefficient = objective.intCoefficientValues[v]
                if (coefficient == 0L || v >= problem.numIntVars) continue
                val domain = problem.rootIntDomain(v)
                value += bigIntOf(coefficient) * bigIntOf(if (coefficient > 0L) domain.min else domain.max)
            }
            return value
        }
    }
}
