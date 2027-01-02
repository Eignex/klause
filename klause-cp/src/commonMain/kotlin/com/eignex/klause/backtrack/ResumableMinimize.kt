package com.eignex.klause.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.selector.IndomainBest
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.bound.StripEnergyMakespanBound
import com.eignex.klause.bound.linearBoundDominates
import com.eignex.klause.bound.linearLowerBound
import com.eignex.klause.engine.GapBoundedSearch
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.engine.SlicePreparation
import com.eignex.klause.engine.SliceWorkAccounting
import com.eignex.klause.engine.terminationReason
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationPreparation
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.baked
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.UnsatCore
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.result.withStats
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentSubscription
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.SingleIntObjective
import com.eignex.klause.solver.resources.LP_WORK_PER_NODE
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.solver.resources.SliceControl
import com.eignex.klause.solver.resources.THEORY_WORK_PER_NODE
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchModelDisposition
import com.eignex.klause.solver.search.SearchModelPolicy
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchRun
import com.eignex.klause.solver.search.SearchRunDisposition
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.completedSearchSample
import com.eignex.klause.solver.validation.checkPointRestrictions
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.unscaledOptimumAcceptance
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.numeric.floorDouble
import com.eignex.klause.util.numeric.toLongOrNull
import com.eignex.klause.util.orFailureOf
import com.eignex.klause.util.runAll
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs
import kotlin.time.TimeSource

// Paused occurs only in pausable mode.
internal sealed interface StepEvent {
    data class Incumbent(val result: MinimizeResult.WithSample) : StepEvent
    data class Terminal(val result: MinimizeResult) : StepEvent
    data object Paused : StepEvent
}

// Every integer of at most this magnitude converts to a double exactly.
private val EXACT_DOUBLE_INTEGER: BigInt = bigIntOf(MAX_EXACT_INTEGER)

// How far the root work of a run has come. LayoutPending and RoundingPending wait for a later slice.
private enum class RootStage { Unopened, LayoutPending, RoundingPending, Complete }

// Branch-and-bound minimization over the shared SearchRun. Owns the incumbent, the LP-relaxation family (built
// once, so warm starts roll across slices), objective-bound propagation and the stats sink lifecycle.
// runUntilEvent advances to the next incumbent, terminal verdict or, in pausable mode, slice-boundary pause, and
// retains all state so the next call resumes mid-tree.
@Suppress("TooGenericExceptionCaught") // ownership boundaries preserve arbitrary primary and cleanup failures
@InternalKlauseApi
class ResumableMinimize(
    // Carries the immutable problem and shared search helpers; the solver holds no per-run state.
    private val solver: BacktrackSolver,
    private val objective: LinearObjective,
    params0: BacktrackParams,
    // true: a fired cancellation is a slice boundary runSlice may resume past; false: a hard terminal stop.
    private val pausable: Boolean = true,
    // Repair owns the handle across fragment terminals and explicitly closes it after the final fragment.
    private val rebindable: Boolean = false,
    private val exactObjectiveBoundSupplier: (() -> BigFraction?)? = null,
    // A containing search charges private work and owns its overspend debt.
    private val ownsWorkDebt: Boolean = true,
    initialCandidate: Sample? = null,
    private val deferredInstallation: Boolean = false,
) : SlicePausableSearch, ReseedGuard, SliceWorkAccounting, SlicePreparation, GapBoundedSearch {
    private val problem: BakedProblem = solver.problem
    private val sink = SolveStatsSink(backend = "backtrack")
    private val slicedOpening = deferredInstallation && !rebindable
    private var openingRepayment = 0L
    override val repaidWork: Long get() = saturatedAdd(openingRepayment, control.repaidWork)
    override var slicePreparationOnly: Boolean = false
        private set

    init {
        if (!slicedOpening) params0.requireClosableGap(problem)
    }
    override val canReseed: Boolean
        get() = !preparationPending && !clausePrimalPaused && !rootPaused && !realLeaf.pending &&
            (!::run.isInitialized || !(run.learnedPropagationPending || traversal.restartImports.pending))
    override val canContinuePreparation: Boolean get() = clausePrimalPaused
    private var initialCandidate = initialCandidate
    private var initialPoolVersion = 0L

    // Unproved leaf coverage cannot become infeasibility or optimality, including under shared cutoffs.
    private var sawIndeterminateLeaf = false

    // The least objective value a leaf approached without attaining. An incumbent at or below it is optimal over those
    // leaves; one above it is not.
    private var unattainedFloor: BigFraction? = null

    // The root relaxation's proved objective bound; it raises the bound an optimality-gap terminal reports.
    private var provedRootBound = Double.NEGATIVE_INFINITY

    // Whether a prune relied on an optimality-gap cutoff below the incumbent's own, and the least such cutoff: every
    // point the search left unseen, and every fact it derived from such a prune, holds only below that cutoff.
    override var appliedOptimalityGap = false
        private set
    override var gapFloor = Double.POSITIVE_INFINITY
        private set

    // What exhaustion proved: no point lies below it outside what the search visited.
    override var exhaustionBound = Double.NEGATIVE_INFINITY
        private set

    private var clausePrimal: MonotoneClausePrimal? = null
    private var clausePrimalStarted = false
    private var clausePrimalPaused = false

    // The slice allowance includes LP and propagation work, so costly nodes consume more of a slice; atomic
    // overspend remains as debt against later slices.
    private var installationPropagationWork = 0L
    private var stripEnergyWork = 0L
    private val scopedSearch = rebindable && deferredInstallation
    private var installationWorkAllowance: (() -> Long)? = null
    private var scopedLpWorkEnd = Long.MAX_VALUE
    private val relaxationProvider = solver.relaxation ?: params0.relaxation?.runtimeHandle()?.provider
    private val lpWork: Long
        get() = (relaxation?.totalSolveWork() ?: 0L) +
            (relaxationProvider?.standaloneWork(sink) ?: 0L) + realLeaf.work
    private val propagationWork: () -> Long = {
        (if (::finite.isInitialized) session.work else installationPropagationWork) +
            (relaxation?.primalPropagationWork ?: 0L) + stripEnergyWork
    }
    private fun componentWork(): Long = if (::finite.isInitialized) finite.componentWork() else 0L
    private val slice = SliceBudget(
        { sink.search.nodeCount + (clausePrimal?.work ?: 0L) },
        { lpWork },
        propagationWork,
        ownsWorkDebt = ownsWorkDebt,
        theoryWork = if (params0.componentFactory == null) null else ::componentWork,
    )
    private val control = SliceControl(
        params0.cancellation,
        slice,
        pausable = pausable,
        forwardAccounting = scopedSearch,
        includeSliceDeadline = false,
    )

    // LpEngine resolves lpConfig, so this carries the caller's params except the slice cancellation and the
    // enumeration filter. One-shot calls retain their invocation token; resumed calls replace it while keeping a
    // bound lifetime scope.
    private var params: BacktrackParams = params0.copy(
        cancellation = control.sliceEnd,
        minHammingDistance = 0,
        recentWindow = 0,
    )

    // The run's single verified incumbent. Producers only offer into it, so one admission rule and one
    // strict-improvement test decide what stands; the stamped version tells a producer whether it installed the
    // improvement. rebind replaces it with an empty fragment incumbent.
    private var incumbents = minimizingSampleExchange(problem, params.toleranceCheck)
    private val bestObj: Double get() = incumbents.current()?.objective?.pruningBound ?: Double.POSITIVE_INFINITY
    private var singleObj: SingleIntObjective? = null
    private var discreteObjective = true
    private var objVarBest: Long? = null
    private var sharedObjVarVersion = 0L
    private var sharedObjVarBest: Long? = null
    private val externalShared = params.objectiveBoundSupplier != null || params.sharedIncumbents != null
    private var lastExternalCutoff = Double.POSITIVE_INFINITY
    private var lastObjBoundAsserted: Long? = null
    private var cutoffRow = false
    private var lastCutoffBound: BigInt? = null
    private var cutoffRowPending = false
    private var sharedCutoffVersion = 0L
    private var sharedCutoffBound: BigInt? = null
    private var externalRowCutoff = Double.NaN
    private var externalRowExact: BigFraction? = null
    private var externalRowBound: BigInt? = null
    private var lastOpenCutoff: Long? = null

    private fun externalCutoff(): Double {
        val bound = params.objectiveBoundSupplier?.invoke() ?: Double.POSITIVE_INFINITY
        if (rebindable) {
            require(!bound.isNaN() && bound <= lastExternalCutoff) {
                "repair objective cutoff must be non-increasing"
            }
            lastExternalCutoff = bound
        }
        return bound
    }

    private fun beatsCutoff(exact: BigFraction, cutoff: Double): Boolean {
        if (cutoff == Double.NEGATIVE_INFINITY) return false
        if (cutoff == Double.POSITIVE_INFINITY) return true
        return exact < checkNotNull(BigFraction.ofDouble(cutoff))
    }

    private fun beatsExternalCutoff(exact: BigFraction?, reported: Double): Boolean {
        val cutoff = externalCutoff()
        val exactCutoff = exactObjectiveBoundSupplier?.invoke()
        return when {
            exactCutoff != null -> exact != null && exact < exactCutoff
            exact != null -> beatsCutoff(exact, cutoff)
            else -> reported < cutoff
        }
    }

    private val resources = SearchInvocationResources().also { owner ->
        owner.own(AutoCloseable { sink.stop() })
    }

    private var realLeaf = if (slicedOpening) NoOpBacktrackRealLeaf else openRealLeaf()

    private fun openRealLeaf(): BacktrackRealLeaf = if (problem.numRealVars == 0) {
        NoOpBacktrackRealLeaf
    } else {
        relaxationProvider?.openRealLeaf(
            BacktrackLeafRequest(
                problem = problem,
                objective = objective,
                params = params,
                sink = sink,
                resources = resources,
                slice = slice,
                pausable = pausable,
                sliceExpired = control::sliceExpired,
                runEndToken = { control.runEnd },
                toleranceCheck = { if (exactObjectiveBoundSupplier?.invoke() != null) null else params.toleranceCheck },
            ),
        ) ?: NoOpBacktrackRealLeaf
    }

    // Whether a leaf's real optimization paused at a slice boundary and resumes with its leaf.
    val leafOptimizationPending: Boolean get() = realLeaf.optimizationPending

    // Built once and kept across slices, so warm starts roll forward. When no relaxation provider is installed, the
    // domain linear bound and strip-energy floor still run natively.
    private val pureContinuousLeaf = problem.numBoolVars == 0 && problem.numIntVars == 0 &&
        problem.numRealVars > 0 && params.componentFactory == null
    private var relaxation: BacktrackOptimizationRelaxation? = null
    private var standaloneStripEnergy: StripEnergyMakespanBound? = null
    private var heldObjectiveCutoff = Double.NaN

    private fun updateHeldObjectiveCutoff(value: Double) {
        heldObjectiveCutoff = value
        relaxation?.heldObjectiveCutoff = value
    }

    private lateinit var finite: FiniteTraversal
    private val cp: CpSearchComponent get() = finite.cp
    private val session: PropagationSession get() = cp.session
    private val searchSession: SearchSession get() = finite.session
    private var decisionLimit = params.decisionLimit
    private lateinit var brancher: BacktrackBrancher
    private lateinit var run: SearchRun
    private var currentAssumptions = params.assumptions
    private var rootStage = RootStage.Unopened

    // Whether a later slice resumes root work this run has begun.
    private val rootPaused: Boolean
        get() = rootStage == RootStage.LayoutPending || rootStage == RootStage.RoundingPending

    private var rootRoundingAttempted = false
    private val pooledIncumbents = params.pooledIncumbents?.let { IncumbentSubscription(it) }
    private val traversal by lazy(LazyThreadSafetyMode.NONE) { OptimizationTraversalPolicy() }

    // Lazy so it binds the session the engine creates.
    private val boundExchange by lazy {
        PortfolioBoundExchange(problem, session, params, objective, singleObj) { gapFloor }
    }

    private var done: MinimizeResult? = null
    private var pendingIncumbent: MinimizeResult.WithSample? = null
    private var pendingNodeIncumbent: MinimizeResult.WithSample? = null
    private var pendingTerminal: MinimizeResult? = null

    // A leaf whose reals descend without limit, as its completion and checked ray; it ends the run.
    private var unboundedLeaf: Pair<Sample, List<BigFraction>>? = null
    private var closed = false
    override val isDone: Boolean get() = done != null

    // The sink's snapshot reads elapsed time without stopping it, so this is meaningful mid-search.
    private var closedOpeningStats: SolveStats? = null
    override val stats: SolveStats get() = closedOpeningStats ?: sink.snapshot()

    override val work: Long get() = saturatedAdd(slice.spent(), repairBindingSteps)

    private var repairBinding: AssumptionBinding? = null
    private var repairBindingSteps = 0L

    override var initialWork: Long = 0L
        private set

    // The session outlives each slice. It polls the run stop directly, independently of traversal's polling cursor.
    private var sessionStop = params0.cancellation
    private var opening = if (slicedOpening) {
        val stop = cancelledWhen({ sessionStop.deadline() }, { sessionStop.workScheduled }) { sessionStop() }
        params.propagationPreparation(problem, stop, sharedIndexes = solver.sharedPropagationIndexes)
    } else null

    private suspend fun SequenceScope<Unit>.prepareRoot(root: PropagationPreparation): PropagationSession? {
        while (true) {
            val ready = root.advance()
            installationPropagationWork = root.work
            if (slicedOpening && root.isUnsat) {
                sink.stop()
                done = if (params.objectiveBoundSupplier != null) {
                    MinimizeResult.Unknown(TerminationReason.SearchExhausted, stats)
                } else {
                    MinimizeResult.Infeasible((problem.baked as? PropagationResult.Unsat)?.let(::coreOf), stats)
                }
                return null
            }
            if (ready != null) return ready
            yield(Unit)
        }
    }

    private var installation: Iterator<Unit>? = sequence {
        val prepared = opening?.let { root ->
            val ready = prepareRoot(root) ?: return@sequence
            params.requireClosableGap(problem)
            realLeaf = openRealLeaf()
            yield(Unit)
            ready
        }
        var boolWeighted = false
        var intWeighted = false
        var single = -1
        var multiple = false
        // Every discrete objective holds its incumbent cutoff as a constraint with reasons: a single integer variable
        // through its bound clause, any other objective through the cutoff row, whatever mix of Boolean and integer
        // terms it has. The row covers every term or is not held: a term the row leaves out could pay for a larger row
        // sum in an improving solution.
        var rowBools = 0
        var rowInts = 0
        var uncovered = false
        for (v in objective.boolWeightValues.indices) {
            if (objective.boolWeightValues[v] != 0L) {
                boolWeighted = true
                if (v < problem.numBoolVars) rowBools++ else uncovered = true
            }
            if ((v + 1) % 256 == 0) yield(Unit)
        }
        for (v in objective.intCoefficientValues.indices) {
            if (objective.intCoefficientValues[v] != 0L) {
                intWeighted = true
                if (single >= 0) multiple = true else single = v
                if (v < problem.numIntVars) rowInts++ else uncovered = true
            }
            if ((v + 1) % 256 == 0) yield(Unit)
        }
        for (v in objective.realCoefficientValues.indices) {
            discreteObjective = discreteObjective && objective.realCoefficientValues[v] == 0.0
            if ((v + 1) % 256 == 0) yield(Unit)
        }
        if (!boolWeighted && discreteObjective && single >= 0 && !multiple) {
            singleObj = SingleIntObjective(single, objective.intCoefficientValues[single] > 0L)
        }
        cutoffRow = discreteObjective && !uncovered && rowBools + rowInts > 0 && singleObj == null
        if (params.objectiveGuidedValues && (boolWeighted || intWeighted)) {
            params = params.copy(valueSelector = SolutionGuided(IndomainBest(objective)))
        }
        val preparedRoot = if (scopedSearch) {
            checkNotNull(prepareRoot(params.propagationPreparation(problem, control.runEnd)))
        } else prepared
        finite = FiniteTraversal(
            problem,
            params,
            preparedRoot ?: params.propagationSession(
                problem, solver.propagationProjection(params.nativeSat ?: true, problem), control.runEnd,
                rebindable = rebindable,
            ),
        )
        if (cutoffRow) {
            session.holdObjectiveCutoff(objective.boolWeightValues, objective.intCoefficientValues)
            // A repair's row rests on its caller's cutoff, which no peer shares.
            if (rebindable) session.withholdsExports = true
        }
        resources.own(AutoCloseable {
            if (this@ResumableMinimize::run.isInitialized) {
                run.releasePendingPropagation()
                traversal.releaseRetainedState()
            }
            finite.releaseLearning()
            cp.releaseRetainedState()
        })
        resources.own(AutoCloseable { params.clauseExchange?.onSearchClose(session) })
        finite.reportTo(sink, firstQuery = true)
        opening = null
        yield(Unit)
        relaxation = relaxationProvider?.let { provider ->
            val opened = resources.own(
                provider.openOptimization(
                    BacktrackOptimizationRequest(
                        problem = problem,
                        objective = objective,
                        params = params,
                        pureContinuousLeaf = pureContinuousLeaf,
                        pausable = pausable,
                        scopedSearch = scopedSearch,
                        sink = sink,
                        tuning = solver.tuning,
                        sharedRootLpPoint = solver.sharedRootLpPoint,
                        nodeWorkAllowance = {
                            if (scopedSearch) {
                                scopedLpWorkRemaining()
                            } else if (pausable && !preparationPending && externalCutoff().isFinite()) {
                                slice.remainingLpWork()
                            } else {
                                null
                            }
                        },
                        rootWorkAllowance = {
                            if (scopedSearch) {
                                scopedLpWorkRemaining()
                            } else if (pausable && !preparationPending) {
                                slice.remainingLpWork()
                            } else {
                                null
                            }
                        },
                    ),
                ),
            )
            opened.preparation().forEach { yield(Unit) }
            opened.hasIncumbentSupplier = { incumbents.current() != null }
            opened
        }
        if (relaxation == null) {
            singleObj?.takeIf { it.ascending }?.let { single ->
                val owner = StripEnergyMakespanBound(problem, single.varId, deferred = true)
                owner.preparation().forEach { yield(Unit) }
                standaloneStripEnergy = owner.takeIf { it.applicable }
            }
        }
        yield(Unit)
        brancher = BacktrackBrancher(
            session, params, sink, relaxation?.branching ?: BacktrackBranching.Selectors,
            nativeConflict = { cp.lastConflict },
            leafColumns = params.leafColumns(session, objective),
            preferCompactDiffnEnds = true,
            tuning = solver.tuning,
        ).also {
            it.attachTo(cp)
        }
        yield(Unit)
        finite.open(
            buildList {
                add(cp)
                addAll(params.componentFactory?.invoke().orEmpty().onEach(resources::ownComponent))
                relaxation?.attachPropagator(session)?.let(::add)
            },
            brancher,
            rebindable,
        )
        check(params.componentFactory != null || !finite.hasMeteredComponents)
        yield(Unit)
        val seeded: PropagationResult = if (deferredInstallation) {
            var result: PropagationResult? = null
            val seed = session.prepareSeed(params.assumptions)
            while (result == null) {
                result = seed.next()
                if (result == null) yield(Unit)
            }
            result
        } else {
            session.seed(params.assumptions)
        }
        finite.settleSeed(seeded)
        if (finite.rootOutcome == null) {
            val initialized: ComponentResult = if (deferredInstallation) {
                var result: ComponentResult? = null
                val initializer = finite.prepareInitialization()
                while (result == null) {
                    result = initializer.next()
                    if (result == null) yield(Unit)
                }
                result
            } else {
                searchSession.initialize()
            }
            finite.settleRoot(initialized)
        }
        finite.baseRootOutcome = finite.rootOutcome
        if (!deferredInstallation) checkInitialization()
        run = searchSession.openRun(problem.numBoolVars, traversal).also {
            it.recordComponentStops = params.onEvent != null
            it.onChargedDecision = relaxation?.chargedDecisionReceipt(params.cancellation)
            it.excludeModelAtRoot = ::excludeModelByObjectiveBound
        }
        val learning = sink.search.learning
        sink.search.learning = { learning() + run.learningAccounting() }
        if (!slicedOpening) initialWork = slice.spent()
    }.iterator()

    override val preparationPending: Boolean
        get() = !closed && (installation != null || rootStage == RootStage.LayoutPending)

    internal val repairInstalled: Boolean get() = installation == null

    internal fun prepareRepair(stop: ExecutionControl, allowance: Long): Long {
        check(rebindable && deferredInstallation && !closed)
        control.setGlobal(stop)
        val before = work
        var steps = 0L
        installationWorkAllowance = {
            ((allowance - steps - (work - before)).coerceAtLeast(0L))
                .coerceAtMost(Long.MAX_VALUE / LP_WORK_PER_NODE) * LP_WORK_PER_NODE
        }
        try {
            while (!repairInstalled && steps < allowance && work - before < allowance - steps && !stop()) {
                advanceInstallation()
                steps++
            }
        } finally {
            installationWorkAllowance = null
        }
        return steps
    }

    private fun advanceInstallation(): Boolean {
        check(!closed) { "search is closed" }
        val pending = installation ?: return true
        try {
            if (pending.hasNext()) pending.next() else installation = null
            return installation == null
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        }
    }

    init {
        if (slicedOpening) {
            sink.start()
            sink.search.learning = { opening?.learning() ?: emptyMap() }
            sink.search.propagationWork = { installationPropagationWork }
            sink.search.rootPropagationWork = sink.search.propagationWork
            sink.search.propagationNanos = { opening?.propagationNanos ?: 0L }
            sink.search.rootPropagationNanos = sink.search.propagationNanos
        } else if (!deferredInstallation) {
            try {
                while (!advanceInstallation()) checkInitialization()
            } catch (failure: Throwable) {
                closeAfter(failure)
                throw failure
            }
        }
    }

    private fun checkInitialization() {
        if (pausable && ((::finite.isInitialized && session.fixpointCancelled) || control.solveCancelled())) {
            throw SearchInitializationCancelled(stats, work)
        }
    }

    override fun runSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        openingRepayment = 0L
        slicePreparationOnly = false
        control.resetRepaidWork()
        done?.let { return it }
        check(!closed) { "search is closed" }
        if (slicedOpening) sessionStop = control.lifetime or allowance.global
        if (slicedOpening && installation != null) {
            val rest = try {
                prepareSlice(allowance)
            } catch (failure: Throwable) {
                closeAfter(failure)
                throw failure
            }
            if (rest == null) {
                slicePreparationOnly = done == null
                return done
            }
            return searchSlice(rest, onIncumbent).also {
                slicePreparationOnly = it == null && (rest.millis == 0L || rest.nodes == 0L)
            }
        }
        return searchSlice(allowance, onIncumbent)
    }

    // Installation may stop between any two steps. The same budget carries fractional work and debt into traversal.
    private fun prepareSlice(allowance: SliceAllowance): SliceAllowance? {
        val global = sessionStop
        control.setGlobal(global)
        val admitted = slice.begin(allowance.millis, allowance.nodes,
            carryDebt = allowance.millis == Long.MAX_VALUE || global.workScheduled)
        openingRepayment = slice.repaidWork
        if (!admitted) return null
        val before = work
        val step = ::advanceInstallation
        while (!global() && !allowance.pause.isCancelled() && !slice.expired()) {
            if (slice.advancePreparation(step)) break
        }
        slice.noteOverspend()
        if (done != null) {
            close()
            return null
        }
        if (installation != null || global() || allowance.pause.isCancelled() || slice.expired()) return null
        val millis = slice.deadline?.let {
            (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds.coerceAtLeast(0L)
        } ?: allowance.millis
        val nodes = if (allowance.nodes < 0L) -1L else (allowance.nodes - (work - before)).coerceAtLeast(0L)
        return SliceAllowance(allowance.global, millis, nodes, pause = allowance.pause)
    }

    private fun searchSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val sliceNodes = allowance.nodes
        val skipBudget = finite.rootOutcome?.refutes == true
        if (!control.beginSlice(allowance.global, allowance.millis, sliceNodes, allowance.pause, skipBudget)) {
            return null
        }
        if (!skipBudget && scopedSearch && sliceNodes >= 0L) {
            // Repeated optional LP passes must leave traversal work in the private grant.
            val lpNodes = (sliceNodes / 2L).coerceAtMost(Long.MAX_VALUE / LP_WORK_PER_NODE)
            scopedLpWorkEnd = saturatedAdd(lpWork, lpNodes * LP_WORK_PER_NODE)
        }
        rootRoundingAttempted = false
        traversal.clauseExchangeEnded = false
        // A counted budget only means something if the search polls on a counted cadence: the run stops
        // where it polls, and the default cadence is tuned by elapsed time, so the pause would land on a
        // different node on a faster machine and every counter downstream would follow.
        run.fixedCancellationCadence = slice.workBounded
        try {
            if (rebindable) externalCutoff()
            while (true) {
                when (val e = runUntilEvent()) {
                    is StepEvent.Incumbent -> onIncumbent(e.result)

                    is StepEvent.Terminal -> return e.result

                    StepEvent.Paused -> {
                        if (!traversal.clauseExchangeEnded) {
                            if (control.sliceCancelled())
                                params.clauseExchange?.onSearchEnd(session)
                            else
                                params.clauseExchange?.onSearchPause(session)
                        }
                        slice.noteOverspend()
                        // Restarts sample root fixings too, but an arm that restarts rarely would show none of its own.
                        sink.search.observeRootFixed(session.rootFixedVariableCount())
                        return null
                    }
                }
            }
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        } finally {
            control.clearPause()
        }
    }

    private fun scopedLpWorkRemaining(): Long? {
        installationWorkAllowance?.let { return it() }
        val remaining = slice.remainingLpWork(reserveNodes = 1L) ?: return null
        return minOf(remaining, (scopedLpWorkEnd - lpWork).coerceAtLeast(0L))
    }

    override fun close() = closeAfter(null)

    // A lazy sequence can be abandoned while suspended, so it must not carry native factors across a yield.
    internal fun releaseForSequenceYield() {
        check(!closed) { "search is closed" }
        runAll({ relaxation?.releasePersistentSolvers() }, { realLeaf.releaseSolvers() })
    }

    private fun closeAfter(failure: Throwable?) {
        if (closed) return
        closed = true
        val primary = failure.orFailureOf {
            if (slicedOpening && (installation != null || opening != null)) closedOpeningStats = sink.snapshot()
        }
        opening = null
        installation = null
        repairBinding = null
        resources.closeAfter(primary)
        if (failure == null && primary != null) throw primary
    }

    // LNS repair: asserts new fragment assumptions above the stable root and resets the fragment incumbent, while
    // atom names, LP warm starts and the cutoff row's bound survive. The caller keeps the cutoff non-increasing, so
    // the row stays valid in every later binding; what was learned under the previous binding retires with it.
    fun rebind(assumptions: Assumptions, decisionBudget: Long) {
        control.setGlobal(control.lifetime)
        startRebind(assumptions)
        if (finite.rootOutcome == null) {
            val binding = finite.binder.prepare(assumptions, withholdsExports = cutoffRow) {
                relaxation?.discardNogoods()
            }
            var status: ComponentResult = ComponentResult.Consistent
            while (status is ComponentResult.Consistent && binding.pending) status = finite.binder.pushNext(binding)
            if (status is ComponentResult.Consistent) status = searchSession.propagate()
            finite.settleRoot(status)
        }
        finishRebind(decisionBudget)
    }

    internal fun advanceRepairBinding(assumptions: Assumptions, decisionBudget: Long, allowance: Long): Boolean {
        check(rebindable && deferredInstallation && repairInstalled && !closed)
        val live = control.lifetime
        control.setGlobal(live)
        if (live()) return false
        val before = work
        val binding = repairBinding?.takeIf { it.assumptions === assumptions } ?: run {
            startRebind(assumptions)
            if (finite.rootOutcome != null) {
                repairBinding = null
                finishRebind(decisionBudget)
                return true
            }
            finite.binder.prepare(assumptions, withholdsExports = cutoffRow) {
                relaxation?.discardNogoods()
            }.also { repairBinding = it }
        }
        fun spent() = allowance >= 0L && work - before >= allowance
        while (true) {
            // A logical grant stops at pin boundaries; one pin's propagation finishes under the live stop policy.
            if (live() || (binding.decisions.isNotEmpty() && spent())) return false
            val last = !binding.pending
            val result = if (last) searchSession.propagate() else finite.binder.pushNext(binding)
            repairBindingSteps++
            if (result is ComponentResult.Indeterminate && (live() || session.fixpointCancelled)) return false
            if (last || result !is ComponentResult.Consistent) {
                finite.settleRoot(result)
                repairBinding = null
                finishRebind(decisionBudget)
                return true
            }
        }
    }

    private fun startRebind(assumptions: Assumptions) {
        check(rebindable) { "search is not rebindable" }
        check(!closed) { "search is closed" }
        check(repairInstalled) { "repair search is not installed" }
        slice.begin(Long.MAX_VALUE, -1L)
        realLeaf.abandon()
        traversal.restartImports.abandon()
        relaxation?.beginRebind()
        currentAssumptions = assumptions
        finite.rootOutcome = finite.baseRootOutcome
        // The binder may pop the level the row last ran at, so the row re-runs at the new conditioned root before
        // anything relies on its fixpoint there.
        if (cutoffRow) {
            cutoffRowPending = true
            updateHeldObjectiveCutoff(Double.NaN)
        }
    }

    private fun finishRebind(decisionBudget: Long) {
        decisionLimit = decisionBudget
        run.resetAtCurrentLevel()
        if (finite.rootOutcome == null) finite.binder.conditionLearning()
        traversal.resetMaintenance(sink.search)
        rootStage = RootStage.Unopened
        relaxation?.finishRebind()
        incumbents = minimizingSampleExchange(problem, params.toleranceCheck)
        objVarBest = null
        lastObjBoundAsserted = null
        lastOpenCutoff = null
        done = null
        pendingIncumbent = null
        pendingNodeIncumbent = null
        pendingTerminal = null
        unboundedLeaf = null
        sawIndeterminateLeaf = false
        realLeaf.forgetStops()
        unattainedFloor = null
    }

    internal fun runUntilEvent(): StepEvent {
        try {
            done?.let { return StepEvent.Terminal(it) }
            check(!closed) { "search is closed" }
            pendingTerminal?.also { pendingTerminal = null }?.let { return terminal(it) }
            finite.rootOutcome?.let { return terminalAtRoot(it) }
            if (realLeaf.pending || run.learnedPropagationPending || traversal.restartImports.pending) {
                return traversalEvent()
            }
            advanceClausePrimal()?.let { return it }
            advanceRoot()?.let { return it }
            unboundedLeaf?.let { return terminal(terminalUnbounded(it)) }
            return traversalEvent()
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        }
    }

    private fun nonPrimalWork(): Long {
        val search = sink.search.nodeCount
        return saturatedAdd(
            saturatedAdd(
                saturatedAdd(search, lpWork / LP_WORK_PER_NODE),
                propagationWork() / PROPAGATION_WORK_PER_NODE,
            ),
            componentWork() / THEORY_WORK_PER_NODE,
        )
    }

    private fun clausePrimalAllowance(): Long {
        val tuning = solver.tuning
        val earned = saturatedAdd(tuning.clausePrimalInitialWork, nonPrimalWork() / tuning.clausePrimalWorkDivisor)
        val spent = clausePrimal?.work ?: 0L
        return (earned - spent).coerceAtLeast(0L)
    }

    private fun ensureClausePrimal(): MonotoneClausePrimal? {
        if (!clausePrimalStarted) {
            if (clausePrimalAllowance() <= 0L) return null
            clausePrimalStarted = true
            if (!rebindable && initialCandidate == null && externalCutoff() == Double.POSITIVE_INFINITY) {
                clausePrimal = MonotoneClausePrimal.create(
                    solver, objective, params, control.runEnd,
                )?.also { resources.own(it) }
                if (clausePrimal != null) sink.search.clausalPrimalStarts++
            }
        }
        return clausePrimal?.takeUnless { it.isDone }
    }

    private fun stepClausePrimal(): Boolean {
        clausePrimalPaused = false
        val primal = ensureClausePrimal() ?: return false
        val allowance = clausePrimalAllowance()
        if (allowance <= 0L) return false
        val millis = slice.deadline?.takeUnless { params.cancellation.workScheduled }?.let {
            (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds.coerceAtLeast(0L)
        } ?: Long.MAX_VALUE
        val sliceNodes = if (pausable) slice.remainingNodes() else -1L
        val nodes = if (sliceNodes < 0L) allowance else minOf(allowance, sliceNodes)
        val proposal = primal.advance(millis, nodes)
        sink.search.clausalPrimalTrials = primal.trials
        sink.search.clausalPrimalModels = primal.models
        sink.search.clausalPrimalProposals = primal.proposals
        sink.search.clausalPrimalRejected = primal.rejected
        sink.search.clausalPrimalInfeasible = primal.infeasible
        sink.search.clausalPrimalIncomplete = primal.incomplete
        if (proposal != null) {
            val cutoff = minOf(bestObj, externalCutoff())
            if (objective.evaluate(proposal) < cutoff && guideBy(proposal)) {
                sink.search.clausalPrimalAccepted++
            }
        }
        if (primal.isDone) {
            primal.close()
            return false
        }
        if (pausable && control.sliceCancelled()) {
            clausePrimalPaused = clausePrimalAllowance() > 0L
            return true
        }
        return false
    }

    // Steps the clause primal beside the root work and the traversal until its earned work or the slice ends.
    // Returns Paused when the slice ends inside it, else null.
    private fun advanceClausePrimal(): StepEvent? = if (stepClausePrimal()) StepEvent.Paused else null

    // Runs what is left of the root work. Returns the event that ends this step, or null when the traversal may go on.
    private fun advanceRoot(): StepEvent? {
        when (rootStage) {
            RootStage.Unopened, RootStage.LayoutPending -> {
                val initial = firstRunWork()
                if (rootStage == RootStage.Unopened) rootStage = RootStage.Complete
                initial?.let {
                    return StepEvent.Incumbent(it.withSourceSemantics(problem.semantics))
                }
                finite.rootOutcome?.let { return terminalAtRoot(it) }
                if (rootStage == RootStage.LayoutPending) return StepEvent.Paused
            }
            RootStage.RoundingPending -> if (!rootRoundingAttempted) {
                slice.untilWorkExpires { rootPrimalWork() }?.let {
                    return StepEvent.Incumbent(it.withSourceSemantics(problem.semantics))
                }
                finite.rootOutcome?.let { return terminalAtRoot(it) }
            }
            RootStage.Complete -> Unit
        }
        if (rootStage == RootStage.RoundingPending) {
            slice.charge()
            if (relaxation?.root?.roundingQueryPaused == true || control.sliceExpired()) return StepEvent.Paused
        }
        return null
    }

    private fun traversalEvent(): StepEvent {
        val e = run.next()
        if (run.hasUnresolvedModels) sawIndeterminateLeaf = true
        unboundedLeaf?.let { return terminal(terminalUnbounded(it)) }
        val incEvent = pendingNodeIncumbent?.let { StepEvent.Incumbent(it.withSourceSemantics(problem.semantics)) }
        pendingNodeIncumbent = null
        fun finish(result: MinimizeResult) = incEvent?.also { pendingTerminal = result } ?: terminal(result)
        return when (e) {
            is SearchRunEvent.Satisfied -> {
                val incumbent = checkNotNull(pendingIncumbent)
                pendingIncumbent = null
                StepEvent.Incumbent(incumbent.withSourceSemantics(problem.semantics))
            }

            SearchRunEvent.Exhausted -> finish(terminalExhausted(null))

            SearchRunEvent.Paused -> incEvent ?: StepEvent.Paused

            is SearchRunEvent.Indeterminate -> when {
                sawIndeterminateLeaf -> {
                    val incumbent = pendingIncumbent
                    pendingIncumbent = null
                    if (incumbent != null)
                        StepEvent.Incumbent(incumbent.withSourceSemantics(problem.semantics))
                    else
                        finish(terminalExhausted(null))
                }

                pausable && control.sliceCancelled() -> incEvent ?: StepEvent.Paused

                // A component that could not decide its part ends the run incomplete, not out of budget.
                e == SearchRunEvent.Indeterminate.Component -> finish(terminalUndecided())

                else -> finish(terminalBudget())
            }
        }
    }

    private fun terminal(result: MinimizeResult): StepEvent {
        val qualified = result.withSourceSemantics(problem.semantics)
        done = qualified
        if (!rebindable) {
            close()
            sink.lpCollector?.snapshot()?.let { done = qualified.withStats(qualified.stats.copy(lp = it)) }
        }
        return StepEvent.Terminal(checkNotNull(done))
    }

    private fun terminalAtRoot(outcome: SearchOutcome): StepEvent = terminal(
        if (outcome is SearchOutcome.Exhausted && outcome.refutes) terminalExhausted(outcome.core)
        else terminalUndecided(),
    )

    private fun terminalExhausted(core: UnsatCore?): MinimizeResult {
        val reason = (run.componentStop?.stopCause ?: searchSession.executionControls.stopCause)?.terminationReason()
            ?: realLeaf.resourceStop ?: TerminationReason.Unsupported
        val b = incumbents.current()
        // A leaf's unattained infimum below the incumbent leaves better values open.
        val floorBelow = unattainedFloor?.let { floor ->
            val best = b?.objective?.exact
            when {
                b == null -> true
                best != null -> floor < best
                else -> floor.toDouble() < b.objective.display
            }
        } == true
        val unresolved = sawIndeterminateLeaf || floorBelow
        if (unresolved) observeIncomplete(SearchEvent.BacktrackIncomplete.Path.UnresolvedLeaf)
        sink.stop()
        val stats = sink.snapshot()
        // Every exact prune read a cutoff no lower than the current external or local one; gap prunes read gapFloor.
        val external = params.objectiveBoundSupplier?.invoke() ?: Double.POSITIVE_INFINITY
        if (!unresolved && !external.isNaN()) exhaustionBound = minOf(gapFloor, external, bestObj)
        val known = maxOf(exhaustionBound, minOf(provedRootBound, gapFloor))
        return when {
            unresolved -> unproved(reason, stats)

            externalShared -> unproved(TerminationReason.SearchExhausted, stats)

            b != null -> MinimizeResult.Optimal(b.assignment, b.objective.display, stats,
                gapBound = if (known < b.objective.display) {
                    params.optimalityGap?.exhaustedBound(bestObj, known)
                } else null)

            else -> MinimizeResult.Infeasible(core, stats)
        }
    }

    private fun terminalUnbounded(leaf: Pair<Sample, List<BigFraction>>): MinimizeResult {
        sink.stop()
        val (sample, direction) = leaf
        return MinimizeResult.Unbounded(sample, objective.evaluate(sample), direction, sink.snapshot())
    }

    private fun terminalUndecided(): MinimizeResult {
        val reason = (run.componentStop?.stopCause ?: searchSession.executionControls.stopCause).terminationReason()
        observeIncomplete(SearchEvent.BacktrackIncomplete.Path.Component)
        sink.stop()
        return unproved(reason, sink.snapshot())
    }

    private fun unproved(reason: TerminationReason, stats: SolveStats): MinimizeResult =
        incumbents.current()?.let { MinimizeResult.BestFound(it.assignment, it.objective.display, reason, stats) }
            ?: MinimizeResult.Unknown(reason, stats)

    private fun observeIncomplete(path: SearchEvent.BacktrackIncomplete.Path) {
        params.onEvent?.let { onEvent ->
            onEvent(SearchEvent.BacktrackIncomplete(path, searchSession.executionControls.stopCause))
            run.componentStop?.let { onEvent(SearchEvent.BacktrackComponentStop(it, run.componentStopReplayed)) }
        }
    }

    private fun terminalBudget(): MinimizeResult {
        val reason = searchSession.executionControls.stopCause?.terminationReason() ?: TerminationReason.BudgetExhausted
        sink.stop()
        sink.timedOut = true
        return unproved(reason, sink.snapshot())
    }

    // Exhausted iff the bound empties the root, proving the incumbent optimal.
    private fun assertObjectiveBoundAtRoot(): SearchRunDisposition {
        if (singleObj == null && cutoffRow) return tightenCutoffRowAtRoot()
        return assertObjectiveVarBoundAtRoot()
    }

    private fun sharedSingleObjBest(selected: SingleIntObjective): Long? {
        val shared = params.sharedIncumbents?.current() ?: return sharedObjVarBest
        if (shared.version == sharedObjVarVersion) return sharedObjVarBest
        sharedObjVarVersion = shared.version
        val sample = shared.assignment
        if (sample.numBoolVars < problem.numBoolVars || sample.numIntVars < problem.numIntVars) {
            return sharedObjVarBest
        }
        val value = sample.intValue(selected.varId)
        val standing = sharedObjVarBest
        if (standing == null || if (selected.ascending) value < standing else value > standing) {
            sharedObjVarBest = value
        }
        return sharedObjVarBest
    }

    private fun effectiveSingleObjBest(selected: SingleIntObjective): Long? {
        val own = objVarBest
        val shared = if (rebindable) null else sharedSingleObjBest(selected)
        return when {
            own == null -> shared
            shared == null -> own
            selected.ascending -> minOf(own, shared)
            else -> maxOf(own, shared)
        }
    }

    private fun assertObjectiveVarBoundAtRoot(): SearchRunDisposition {
        val selected = singleObj ?: return SearchRunDisposition.Continue
        val objectiveVar = selected.varId
        val b = effectiveSingleObjBest(selected) ?: return SearchRunDisposition.Continue
        val ascending = selected.ascending
        if (ascending && b == Long.MIN_VALUE) return SearchRunDisposition.Exhausted
        if (!ascending && b == Long.MAX_VALUE) return SearchRunDisposition.Exhausted
        val threshold = if (ascending) b - 1 else b + 1
        if (threshold == lastObjBoundAsserted) return SearchRunDisposition.Continue
        val result = session.assertObjectiveBound(objectiveVar, threshold, atMost = ascending)
        if (session.fixpointCancelled) {
            updateHeldObjectiveCutoff(Double.NaN)
            return if (pausable) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
        }
        lastObjBoundAsserted = threshold
        if (result is PropagationResult.Unsat) return SearchRunDisposition.Exhausted
        val coeff = objective.intCoefficientValues[objectiveVar]
        val refuted = bigIntOf(coeff) * bigIntOf(b) + bigIntOf(objective.constant)
        updateHeldObjectiveCutoff(if (refuted.abs() <= EXACT_DOUBLE_INTEGER) refuted.toDouble() else Double.NaN)
        return SearchRunDisposition.Continue
    }

    // Holds the strict improvement over the best incumbent this search knows, its own or a shared one, on the
    // session's cutoff row; a repair reads its binding's cutoff in place of a shared incumbent. Exhausted iff it
    // empties the root.
    private fun tightenCutoffRowAtRoot(): SearchRunDisposition {
        val bound = cutoffRowTarget() ?: return SearchRunDisposition.Continue
        val last = lastCutoffBound
        // A model that improves nothing still re-runs the row, so the root it is blocked at holds the row's fixpoint,
        // which the skipped domain-sum prune relies on.
        val target = if (last != null && bound >= last) last else bound
        lastCutoffBound = target
        val result = session.tightenObjectiveCutoff(target)
        if (result == null) {
            // The session reverted the cut fixpoint, so the root lacks the row's fixpoint: the domain-sum prune runs
            // at every cutoff until a later root re-runs the row.
            updateHeldObjectiveCutoff(Double.NaN)
            cutoffRowPending = true
            return if (pausable) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
        }
        cutoffRowPending = false
        if (result is PropagationResult.Unsat) return SearchRunDisposition.Exhausted
        // From the incumbent's objective value on, every node already fails the row, so the domain-sum prune would
        // repeat it.
        val refuted = target + BIG_ONE + bigIntOf(objective.constant)
        updateHeldObjectiveCutoff(if (refuted.abs() <= EXACT_DOUBLE_INTEGER) refuted.toDouble() else Double.NaN)
        return SearchRunDisposition.Continue
    }

    // A repair takes only its binding's cutoff: its fragment incumbents never bind the row, since the next binding's
    // cutoff may admit points no better than them and a row bound never loosens.
    private fun cutoffRowTarget(): BigInt? {
        if (rebindable) return externalCutoffRowBound()
        val own = incumbents.current()?.assignment?.let { objectiveCutoffRowBound(objective, it) }
        val shared = sharedCutoffRowBound()
        return when {
            own == null -> shared
            shared == null || own <= shared -> own
            else -> shared
        }
    }

    // The row bound of a repair binding's cutoff, from the value admission compares against: the caller's exact
    // cutoff, else the exact value of its floating one, so the row admits exactly the points the caller asked for. The
    // caller's cutoff never increases, so neither does this bound, and whatever the row derived holds in every later
    // binding.
    private fun externalCutoffRowBound(): BigInt? {
        val exact = exactObjectiveBoundSupplier?.invoke()
        val cutoff = externalCutoff()
        if (cutoff == externalRowCutoff && exact == externalRowExact) return externalRowBound
        val value = exact ?: if (cutoff.isFinite()) BigFraction.ofDouble(cutoff) else null
        val bound = value?.let { (it - BigFraction.ofLong(objective.constant)).ceilInteger() - BIG_ONE }
        val held = lastCutoffBound
        require(held == null || (bound != null && bound <= held)) { "repair objective cutoff must be non-increasing" }
        externalRowCutoff = cutoff
        externalRowExact = exact
        externalRowBound = bound
        return bound
    }

    // The row bound of the best shared incumbent, evaluated exactly from its verified assignment, so neither the
    // rounded cutoff the bound supplier reports nor any optimality gap reaches the row. Null until a shared incumbent
    // assigns every problem variable.
    private fun sharedCutoffRowBound(): BigInt? {
        val shared = params.sharedIncumbents?.current() ?: return sharedCutoffBound
        if (shared.version == sharedCutoffVersion) return sharedCutoffBound
        sharedCutoffVersion = shared.version
        val sample = shared.assignment
        if (sample.numBoolVars < problem.numBoolVars || sample.numIntVars < problem.numIntVars) return sharedCutoffBound
        val bound = objectiveCutoffRowBound(objective, sample)
        val standing = sharedCutoffBound
        if (standing == null || bound < standing) sharedCutoffBound = bound
        return sharedCutoffBound
    }

    private fun hasPendingSharedCutoff(): Boolean {
        if (rebindable) return false
        singleObj?.let { selected ->
            val shared = sharedSingleObjBest(selected) ?: return false
            val last = lastObjBoundAsserted
            return when {
                selected.ascending -> shared == Long.MIN_VALUE || last == null || shared - 1 < last
                else -> shared == Long.MAX_VALUE || last == null || shared + 1 > last
            }
        }
        if (cutoffRow) {
            if (cutoffRowPending) return true
            val shared = sharedCutoffRowBound() ?: return false
            val last = lastCutoffBound
            return last == null || shared < last
        }
        return false
    }

    // A shared incumbent better than the held objective bound enters at the search root, where no open level holds a
    // deduction made under the old bound; a cutoff row whose fixpoint was cut re-runs there too. A repair takes its
    // binding's cutoff here, at the binding's conditioned root: the levels below hold only its assumptions and
    // deductions made under a bound no tighter than the new one, which stay valid under it. Exhausted iff it empties
    // the root.
    private fun followCutoffAtRoot(): SearchRunDisposition {
        if (singleObj != null) {
            if (!hasPendingSharedCutoff()) return SearchRunDisposition.Continue
            val asserted = assertObjectiveVarBoundAtRoot()
            if (asserted != SearchRunDisposition.Continue) return asserted
            return publishRootToPeers()
        }
        if (!cutoffRow) return SearchRunDisposition.Continue
        if (!cutoffRowPending) {
            val shared = (if (rebindable) externalCutoffRowBound() else sharedCutoffRowBound())
                ?: return SearchRunDisposition.Continue
            val last = lastCutoffBound
            if (last != null && shared >= last) return SearchRunDisposition.Continue
        }
        val tightened = tightenCutoffRowAtRoot()
        if (tightened != SearchRunDisposition.Continue) return tightened
        return publishRootToPeers()
    }

    // Bounds open columns from the incumbent cutoff at level 0; see objectiveCutoffBounds. Re-runs only after an
    // improvement. It removes non-improving solutions, so only optimization reaches it, never enumeration.
    private fun tightenOpenColumnsAtRoot(): Boolean {
        val exact = incumbents.current()?.objective?.exact
        val value = if (exact != null) {
            if (exact.den != BIG_ONE || !exact.num.fitsLong()) return false
            exact.num.toLongExact()
        } else {
            bestObj.toLongOrNull()?.takeIf { it.toDouble() == bestObj } ?: return false
        }
        val last = lastOpenCutoff
        if (last != null && value >= last) return false
        lastOpenCutoff = value
        for (b in objectiveCutoffBounds(problem, objective, value)) {
            if (session.implyIntAtMost(b.varId, b.hi) is PropagationResult.Unsat) return true
        }
        return false
    }

    // Returns the incumbent to surface when this call installed it, else null. Admission is sampleAdmission's.
    private fun recordIfImproving(
        sample: Sample,
        o: Double,
        startingWitness: Boolean = false,
    ): MinimizeResult.WithSample? {
        val exact = exactSourceObjective(objective, sample, params.toleranceCheck)
        if (rebindable && exact == null) {
            sawIndeterminateLeaf = true
            return null
        }
        val cutoff = externalCutoff()
        val matchesCutoff = startingWitness && cutoff.isFinite() &&
            (exact?.let { it == BigFraction.ofDouble(cutoff) } ?: (o == cutoff))
        if (cutoff.isNaN() || (!matchesCutoff && !beatsExternalCutoff(exact, o))) {
            return null
        }
        val score = SourceObjectiveScore(o, exact)
        if (rebindable && !score.display.isFinite()) {
            sawIndeterminateLeaf = true
            return null
        }
        if (incumbents.offer(sample, score) !is Publication.Installed) return null
        singleObj?.let { objVarBest = sample.intValue(it.varId) }
        if (!startingWitness) {
            brancher.onSolution(sample)
            params.improvedSolutionSink?.invoke(sample, score.display)
            params.onEvent?.invoke(SearchEvent.Incumbent(score.display))
        }
        // A caller that stops consuming the stream holds only the last step it saw, so each incumbent carries the
        // counters as they stand.
        return MinimizeResult.BestFound(sample, score.display, TerminationReason.BudgetExhausted, sink.snapshot())
    }

    // A point this arm did not reach through its own propagation only steers the next branches.
    private fun guideBy(proposal: Sample): Boolean {
        if (!::brancher.isInitialized || proposal.numBoolVars != problem.numBoolVars ||
            proposal.numIntVars != problem.numIntVars
        )
            return false
        brancher.importPooledSolution(proposal, guideValues = true, replay = true)
        return true
    }

    // Pre-search root work: cut pool harvest, root relaxation bound, shaving, bound exchange and primal probes. Runs
    // on the first engine step so the live cancellation gates the LP solves; rootLpBudget bounds the root LP by counted
    // work. Interrupted rounding retains its basis for later slices.
    private fun firstRunWork(): MinimizeResult.WithSample? {
        if (!slicedOpening && rootStage != RootStage.LayoutPending) sink.start()
        return slice.untilWorkExpires { firstRunWorkBody() }
    }

    private fun revalidateInitialCandidate(): MinimizeResult.WithSample? {
        val sample = initialCandidate ?: return null
        initialCandidate = null
        val budget = relaxation?.root?.effectiveWorkLimit?.takeIf { it > 0L }?.let {
            (it / solver.tuning.lpVerifyWorkDivisor).coerceAtLeast(1L)
        }
        var spent = 0L
        val token = if (budget == null) {
            params.cancellation
        } else {
            val meter = WorkMeter { units ->
                spent = saturatedAdd(spent, units)
                params.cancellation.charge(units)
            }
            val combined = params.cancellation or ExecutionControl(Cancellation { spent >= budget })
            object : ExecutionControl(combined) {
                override val accounting: WorkMeter get() = meter
                override fun isCancelled(): Boolean = combined()
                override fun nonQuotaCancelled(): Boolean = combined.nonQuotaCancelled()
                override fun deadline() = combined.deadline()
                override val stopPolling get() = combined.stopPolling
                override val workScheduled get() = combined.workScheduled
            }
        }
        // A pooled point this run cannot adopt still guides its first dive.
        val accepted = engineLeaf(sample, token, remainingWork = {
            budget?.let { (it - spent).coerceAtLeast(0L) }
        }) ?: return null.also { if (!token()) guideBy(sample) }
        return recordIfImproving(accepted, objective.evaluate(accepted), startingWitness = !rebindable)
    }

    // A sample whose discrete part an engine already propagated outside this run's assumptions: only those pins, the
    // rows propagation leaves to a check, and the real completion remain. A checked ray is kept in unboundedLeaf. Null,
    // with the reason given to onDecline, when any refuses it or the token stops it.
    private fun engineLeaf(
        sample: Sample,
        token: ExecutionControl,
        remainingWork: () -> Long? = { null },
        onDecline: (String) -> Unit = {},
    ): Sample? {
        fun decline(outcome: String): Sample? {
            onDecline(if (token()) "CANCELLED" else outcome)
            return null
        }
        if (params.componentFactory != null) return decline("EXTRA_COMPONENTS")
        if (token()) return decline("CANCELLED")
        if (sample.numBoolVars != problem.numBoolVars || sample.numIntVars != problem.numIntVars) {
            return decline("INVALID_COORDINATES")
        }
        if (checkPointRestrictions(sample, currentAssumptions, token) { token.charge(1L) } != null) {
            return decline("PINS_REJECTED")
        }
        if (session.projection.discreteFloatRows.violatedBy(sample, token)?.isEmpty() != true) {
            return decline("ROWS_REJECTED")
        }
        val leaf = if (problem.numRealVars == 0 || carriesAcceptedReals(sample))
            sample else {
            val realWorkLimit = remainingWork()?.also { if (it <= 0L) return decline("CANCELLED") } ?: 0L
            val real = realLeaf.complete(sample, token, realWorkLimit)
            when (real) {
                is BacktrackLeafOutcome.Completed -> sample.copy(reals = real.reals, exactReals = real.exactReals)

                is BacktrackLeafOutcome.Unbounded -> {
                    val completed = sample.copy(reals = real.reals, exactReals = real.exactReals)
                    if (!token()) unboundedLeaf = completed to real.direction
                    return decline("REAL_UNBOUNDED")
                }

                BacktrackLeafOutcome.Infeasible -> return decline("REAL_INFEASIBLE")

                is BacktrackLeafOutcome.Indeterminate -> return decline("REAL_${real.label}")
            }
        }
        return if (token()) decline("CANCELLED") else leaf
    }

    // A point that already holds in the source needs no leaf LP. Under a declared tolerance the strict reading of the
    // rows decides, so a point that only drifts within the scaled rows is still polished.
    private fun carriesAcceptedReals(sample: Sample): Boolean {
        if (sample.numRealVars != problem.numRealVars || !params.toleranceCheck.permitsToleranceOptimum()) return false
        val check = params.toleranceCheck.unscaledOptimumAcceptance() ?: params.toleranceCheck
        return check?.invoke(sample) == true
    }

    private fun prepareRootLayout(pause: ExecutionControl) {
        if (relaxation?.root?.prepareLayout(control.runEnd, pause) == false) rootStage = RootStage.LayoutPending
    }

    private val rootHost = object : BacktrackRootHost {
        override val session: PropagationSession get() = this@ResumableMinimize.session
        override val singleObjective: SingleIntObjective? get() = singleObj
        override val decisionLimit: Long get() = this@ResumableMinimize.decisionLimit
        override val provedRootBound: Double get() = this@ResumableMinimize.provedRootBound

        override fun noteProvedRootBound(bound: Double) {
            if (bound > this@ResumableMinimize.provedRootBound) this@ResumableMinimize.provedRootBound = bound
        }

        override fun acceptPrimalProposal(
            proposal: Sample,
            token: ExecutionControl,
            onDecline: (String) -> Unit,
        ): MinimizeResult.WithSample? {
            val leaf = engineLeaf(proposal, token, onDecline = onDecline) ?: return null
            val installed = recordIfImproving(leaf, objective.evaluate(leaf))
            if (installed == null) onDecline(if (token()) "CANCELLED" else "NON_IMPROVING")
            return installed
        }

        override fun pooledInitial(): Sample? =
            if (problem.numRealVars > 0) params.pooledIncumbents?.current()?.assignment else null

        override fun solveCancelled(): Boolean = control.solveCancelled()

        override fun linearDomainLowerBound(): Double? =
            linearLowerBound(objective, session).takeUnless { it == Long.MIN_VALUE }?.floorDouble()
    }

    private fun firstRunWorkBody(): MinimizeResult.WithSample? {
        // Reads Unopened while the work runs: the relaxation allowances test preparationPending, which holds only for
        // a layout that waits for a later slice.
        rootStage = RootStage.Unopened
        if (scopedSearch) {
            // The traversal's node LP reads the rebound trail. The source-root primal owners have
            // their own assumptions and allowance, so a private scope has no use for those owners.
            prepareRootLayout(control.sliceEnd)
            return null
        }
        if (initialCandidate == null && pausable && !rebindable && externalShared &&
            traversal.restart.schedule === NoRestartSchedule
        ) {
            params.pooledIncumbents?.current()?.takeIf { it.version > initialPoolVersion }?.let {
                initialPoolVersion = it.version
                initialCandidate = it.assignment
            }
        }
        revalidateInitialCandidate()?.let {
            relaxation?.root?.discardLayout()
            if (applyObjectiveBound() == SearchRunDisposition.Exhausted) finite.rootOutcome = SearchOutcome.Exhausted()
            return it
        }
        if (unboundedLeaf != null || pureContinuousLeaf) return null
        prepareRootLayout(if (pausable) params.cancellation else ExecutionControl.Never)
        if (rootStage == RootStage.LayoutPending) return null
        relaxation?.root?.runPreparation(rootHost)
        if (singleObj?.let { applyStripEnergyFloor(it.varId) } is PropagationResult.Unsat) {
            finite.rootOutcome = SearchOutcome.Exhausted()
            return null
        }
        boundExchange.applySharedFloor()
        // Publish the root floor (post-shaving) so peers see the bound this arm proved up front.
        boundExchange.publishFloor()
        // Exchange globally-valid level-0 variable tightenings: import peers' first, then publish this
        // arm's (root propagation + shaving), before any incumbent-relative fixing runs.
        boundExchange.importGlobalVarBounds()
        boundExchange.publishGlobalVarBounds()
        rootPrimalWork()?.let { return it }
        if (rootStage == RootStage.RoundingPending) return null
        return null
    }

    private fun applyStripEnergyFloor(objectiveVar: Int): PropagationResult? {
        val workBefore = stripEnergyWork
        val charge: (Long) -> Unit = { visits -> stripEnergyWork = saturatedAdd(stripEnergyWork, visits) }
        val floor = relaxation?.stripEnergyFloor(session, params.cancellation, charge)
            ?: standaloneStripEnergy?.floor(session, params.cancellation, charge)
        if (stripEnergyWork > workBefore) sink.search.noteNativeCount("stripWholeJobWork", stripEnergyWork - workBefore)
        if (floor == null) return null
        if (floor.value <= session.intDomain(objectiveVar).min) return null
        // Only a raise under assumptions needs bound atoms.
        if (session.decisionLevel != 0) {
            return session.implyIntAtLeastWithReason(objectiveVar, floor.value, floor.reason)
        }
        val result = session.implyIntAtLeast(objectiveVar, floor.value)
        if (floor.fromWholeJobs && result is PropagationResult.Implied && !session.fixpointCancelled) {
            sink.search.noteNativeCount("stripWholeJobRaises", 1L)
        }
        return result
    }

    private fun rootPrimalWork(): MinimizeResult.WithSample? {
        rootRoundingAttempted = true
        val rootRelaxation = relaxation?.root ?: run {
            rootStage = RootStage.Complete
            return null
        }
        val outcome = rootRelaxation.runPrimal(rootHost)
        if (outcome.refuted) finite.rootOutcome = SearchOutcome.Exhausted()
        rootStage = if (outcome.roundingPending) RootStage.RoundingPending else RootStage.Complete
        return if (outcome.roundingPending) null else outcome.incumbent
    }

    private fun pruneLinearDomainBound(effectiveBound: Double): BacktrackPruneResult {
        if (!discreteObjective || effectiveBound >= heldObjectiveCutoff) return BacktrackPruneResult.Expanded
        if (!effectiveBound.isFinite() || abs(effectiveBound) >= MAX_EXACT_INTEGER_DOUBLE) {
            return if (linearBoundDominates(objective, session, effectiveBound)) {
                BacktrackPruneResult.Pruned(bound = effectiveBound)
            } else {
                BacktrackPruneResult.Expanded
            }
        }
        val lower = linearLowerBound(objective, session)
        if (lower == Long.MIN_VALUE || lower < effectiveBound) return BacktrackPruneResult.Expanded
        val bound = if (abs(lower.toDouble()) < MAX_EXACT_INTEGER_DOUBLE) lower.toDouble() else effectiveBound
        return BacktrackPruneResult.Pruned(bound = bound)
    }

    private inner class OptimizationNodePolicy : SearchNodePolicy {
        override fun beforeBranch(context: SearchContext): SearchNodeDisposition {
            if (pendingNodeIncumbent != null) return SearchNodeDisposition.Pause
            slice.charge()
            if (pausable && slice.workExpired()) return SearchNodeDisposition.Pause
            traversal.nodeStop(traversal.simplify(context, false))?.let { return it }
            if (context.decisionLevel == run.rootLevel) {
                traversal.nodeStop(followCutoffAtRoot())?.let { return it }
            }
            val externalBound = externalCutoff()
            val effectiveBound = if (externalBound < bestObj) externalBound else bestObj
            if (rebindable && discreteObjective) {
                val externalExact = exactObjectiveBoundSupplier?.invoke()
                val localExact = incumbents.current()?.objective?.exact
                val exactBound = when {
                    externalExact == null -> localExact
                    localExact == null || externalExact < localExact -> externalExact
                    else -> localExact
                }
                val dominated = if (exactBound != null)
                    linearBoundDominates(objective, session, exactBound)
                else
                    linearBoundDominates(objective, session, effectiveBound)
                if (dominated) return SearchNodeDisposition.Prune
            }
            // Persistent LP fixings may use only a cutoff that survives every later repair. Elsewhere a node whose
            // bound lies within the optimality gap of the incumbent holds no point the search must still find.
            val lpBound = if (rebindable) externalBound
            else params.optimalityGap?.cutoff(effectiveBound) ?: effectiveBound
            val gapCutoff = lpBound < effectiveBound
            val result = relaxation?.pruneNode(
                BacktrackNodePruneRequest(
                    session = session,
                    decisionLevel = context.decisionLevel,
                    lpBound = lpBound,
                    effectiveBound = effectiveBound,
                    gapCutoff = gapCutoff,
                    singleObjVarId = singleObj?.varId ?: -1,
                    singleObjAscending = singleObj?.ascending ?: true,
                    onPrimalProposal = { p ->
                        rootHost.acceptPrimalProposal(p, params.cancellation) {}?.also { pendingNodeIncumbent = it }
                    },
                ),
            ) ?: pruneLinearDomainBound(lpBound)
            if (result !is BacktrackPruneResult.Pruned) return SearchNodeDisposition.Expand
            // Fixings read the incumbent's own cutoff, so only a prune whose bound stays below that cutoff relies on
            // the gap; it and everything learned from it hold only for points below the recorded bound.
            val gap = params.optimalityGap
            if (gapCutoff && gap != null) {
                val proved = gap.proved(result.bound)
                if (proved < effectiveBound) {
                    appliedOptimalityGap = true
                    if (proved < gapFloor) gapFloor = proved
                }
            }
            return traversal.refutedByRelaxation(result)
        }
    }

    private inner class IncumbentPolicy : SearchModelPolicy {
        override fun onModel(
            model: AssembledSearchModel,
            context: SearchContext,
        ): SearchModelDisposition {
            val sample = model.valueOf(completedSearchSample) ?: checkNotNull(model.valueOf(cp.assignmentKey))
            var unresolved = false
            var incomplete = false
            var resourceStopped = false
            val incumbent = if (problem.numRealVars == 0) {
                recordIfImproving(sample, objective.evaluate(sample))
            } else {
                val real = realLeaf.search(sample) ?: return SearchModelDisposition.Pause
                resourceStopped = realLeaf.stoppedAt(real)
                when (real) {
                    BacktrackLeafOutcome.Infeasible -> null

                    is BacktrackLeafOutcome.Indeterminate -> {
                        real.unattainedInfimum?.let {
                            return infimumLeaf(sample, null, null, real.uncertifiedReals, it)
                        }
                        val witness = real.uncertifiedReals?.let { sample.copy(reals = it, exactReals = null) }
                        val accepted = witness != null && !params.cancellation() &&
                            params.toleranceCheck?.invoke(witness) == true && !params.cancellation()
                        if (pausable && params.cancellation()) return SearchModelDisposition.Pause
                        val published = if (accepted) {
                            recordIfImproving(checkNotNull(witness), objective.evaluate(witness))
                        } else {
                            null
                        }
                        incomplete = published != null
                        unresolved = published == null
                        published
                    }

                    // A checked ray ends the run whatever the incumbent: no objective value bounds the model.
                    is BacktrackLeafOutcome.Unbounded -> {
                        unboundedLeaf = sample.copy(reals = real.reals, exactReals = real.exactReals) to real.direction
                        null
                    }

                    is BacktrackLeafOutcome.Completed -> {
                        real.unattainedInfimum?.let {
                            return infimumLeaf(sample, real.reals, real.exactReals, real.uncertifiedReals, it)
                        }
                        // A tolerance optimum completes the leaf on purpose: the source's own semantics accept it.
                        if (!real.optimal) incomplete = true
                        val full = sample.copy(reals = real.reals, exactReals = real.exactReals)
                        recordIfImproving(full, objective.evaluate(full))
                    }
                }
            }
            realLeaf.finishLeaf()
            pendingIncumbent = incumbent
            return when {
                unboundedLeaf != null -> SearchModelDisposition.Surface

                resourceStopped -> {
                    sawIndeterminateLeaf = true
                    if (incumbent != null) run.surfaceSkippedModel()
                    SearchModelDisposition.Skip
                }

                unresolved || incomplete -> SearchModelDisposition.Retry(surface = incumbent != null)

                incumbent == null -> SearchModelDisposition.Continue

                else -> SearchModelDisposition.Surface
            }
        }

        // A leaf whose objective approaches infimum without attaining it. Its point stands as an incumbent, and the
        // leaf is passed over without a nogood: values between the infimum and its point stay open, so the leaf's
        // floor bounds what the terminal may claim instead of the run-wide indeterminate flag.
        private fun infimumLeaf(
            sample: Sample,
            reals: DoubleArray?,
            exactReals: List<BigFraction>?,
            uncertifiedReals: DoubleArray?,
            infimum: BigFraction,
        ): SearchModelDisposition {
            val discrete = sample.copy(reals = DoubleArray(problem.numRealVars),
                exactReals = List(problem.numRealVars) { BigFraction.ZERO })
            val floor = objective.evaluateExact(discrete) + infimum
            unattainedFloor = unattainedFloor?.let { if (floor < it) floor else it } ?: floor
            val point = if (exactReals != null && reals != null) {
                sample.copy(reals = reals, exactReals = exactReals)
            } else {
                uncertifiedReals?.let { sample.copy(reals = it, exactReals = null) }
                    ?.takeIf { params.toleranceCheck?.invoke(it) == true }
            }
            if (pausable && params.cancellation()) return SearchModelDisposition.Pause
            realLeaf.finishLeaf()
            pendingIncumbent = point?.let { recordIfImproving(it, objective.evaluate(it)) }
            return SearchModelDisposition.Skip
        }
    }

    private inner class OptimizationTraversalPolicy :
        FiniteTraversalPolicy(cp, params, sink.search, solver.tuning, rebindable) {
        override fun drainRelaxationNogoods(): List<RelaxationNogood> = relaxation?.drainNogoods().orEmpty()
        override val scopeNogoodsToBinding = true
        override val sliced get() = pausable
        override fun pauses(): Boolean = pausable
        override fun continueCap(context: SearchContext): Boolean = context.decisionLevel == 0
        override fun interruptedCap(): SearchRunDisposition = interruption()

        override val solveParams: SearchSolveParams
            get() = SearchSolveParams(
                maxDecisions = params.nodeBudget?.allowance?.decisionsLeft() ?: Long.MAX_VALUE, restart = restart,
            )

        // A decision charges both decisionLimit, which bounds one slice and is refilled whenever a driver re-enters,
        // and the solve-spanning nodeBudget.
        override val decisionBudget = SearchDecisionBudget {
            val withinSlice = --decisionLimit >= 0L
            val budget = params.nodeBudget?.allowance ?: return@SearchDecisionBudget withinSlice
            budget.spend()
            withinSlice && !budget.exhausted()
        }
        override val observer = brancher
        override val modelPolicy: SearchModelPolicy = IncumbentPolicy()
        override val pauseBeforeDecision: () -> Boolean = {
            val expired = control.workOrPauseExpired()
            pausable && expired
        }
        override val restartBeforeBranch: () -> Boolean = {
            (!pausable || !slice.workExpired()) && hasPendingSharedCutoff()
        }
        override val nodePolicy: SearchNodePolicy = OptimizationNodePolicy()

        override fun afterResume(): SearchRunDisposition {
            if (realLeaf.pending) return SearchRunDisposition.Continue
            boundExchange.applySharedFloor()
            val local = incumbents.current()
            if (params.valueSelector is SolutionGuided && (local != null || relaxation?.isBoundingEnabled == true)) {
                pooledIncumbents?.poll()?.takeIf { local == null || it.objective < local.objective.display }?.let {
                    brancher.importPooledSolution(it.assignment, guideValues = true, replay = local == null)
                }
            }
            return SearchRunDisposition.Continue
        }

        override fun onModelBlocked(context: SearchContext): SearchRunDisposition = applyObjectiveBound()

        override fun beforeRestartMaintenance(): SearchRunDisposition {
            relaxation?.exchangeCuts()
            val bound = applyObjectiveBound()
            if (bound != SearchRunDisposition.Continue) return bound
            boundExchange.applySharedFloor()
            boundExchange.publishFloor()
            boundExchange.importGlobalVarBounds()
            return SearchRunDisposition.Continue
        }

        override fun afterRestartMaintenance(): SearchRunDisposition {
            // A restart is a root, so a pooled point replays from a consistent prefix when no local incumbent exists.
            pooledIncumbents?.poll()?.let {
                brancher.importPooledSolution(it.assignment, replay = incumbents.current() == null)
            }
            if (stepClausePrimal()) return SearchRunDisposition.Pause
            return if (control.solveCancelled()) interruption() else SearchRunDisposition.Continue
        }
    }

    @Suppress("ReturnCount")
    private fun excludeModelByObjectiveBound(
        model: AssembledSearchModel,
    ): SearchRunDisposition? {
        if (rebindable || problem.numRealVars != 0) return null
        val selected = singleObj ?: return null
        val sample = model.valueOf(completedSearchSample) ?: model.valueOf(cp.assignmentKey) ?: return null
        val best = effectiveSingleObjBest(selected) ?: return null
        val value = sample.intValue(selected.varId)
        val excluded = if (selected.ascending) best <= value else best >= value
        if (!excluded) return null
        if (selected.ascending && best == Long.MIN_VALUE) return SearchRunDisposition.Exhausted
        if (!selected.ascending && best == Long.MAX_VALUE) return SearchRunDisposition.Exhausted
        return applyObjectiveBound()
    }

    private fun applyObjectiveBound(): SearchRunDisposition {
        session.installObjectiveBoolBound(objective.boolWeightValues)
        if (rebindable) return SearchRunDisposition.Continue
        val asserted = assertObjectiveBoundAtRoot()
        if (asserted != SearchRunDisposition.Continue) return asserted
        if (tightenOpenColumnsAtRoot()) return SearchRunDisposition.Exhausted
        return publishRootToPeers()
    }

    // Objective cutoffs alter native CP bounds at the root; peers must see the tightened facts.
    private fun publishRootToPeers(): SearchRunDisposition {
        if (params.componentFactory == null) return SearchRunDisposition.Continue
        val initialized = cp.initialize(searchSession)
        val result = if (initialized == ComponentResult.Consistent) searchSession.propagate() else initialized
        return when (result) {
            ComponentResult.Consistent -> SearchRunDisposition.Continue
            is ComponentResult.Conflict -> SearchRunDisposition.Exhausted
            ComponentResult.Indeterminate -> SearchRunDisposition.Indeterminate
        }
    }
}

// The bound `Σ terms ≤ T − 1` of a cutoff row, T being the objective's working terms at [incumbent] without the
// constant: the strict improvement every later incumbent must make, exact over integers, and independent of any
// optimality gap, which only node pruning reads.
internal fun objectiveCutoffRowBound(objective: LinearObjective, incumbent: Sample): BigInt {
    var terms = BIG_ZERO
    for (b in objective.boolWeightValues.indices) {
        val w = objective.boolWeightValues[b]
        if (w == 0L) continue
        require(b < incumbent.numBoolVars) { "the incumbent must assign every objective term" }
        if (incumbent.boolValue(b)) terms += bigIntOf(w)
    }
    for (i in objective.intCoefficientValues.indices) {
        val c = objective.intCoefficientValues[i]
        if (c == 0L) continue
        require(i < incumbent.numIntVars) { "the incumbent must assign every objective term" }
        terms += bigIntOf(c) * bigIntOf(incumbent.intValue(i))
    }
    require(objective.realCoefficientValues.all { it == 0.0 }) { "a cutoff row covers no real term" }
    return terms - BIG_ONE
}
