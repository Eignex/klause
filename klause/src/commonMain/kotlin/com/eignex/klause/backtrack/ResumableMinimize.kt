package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.lp.LpHints
import com.eignex.klause.backtrack.lp.lbTreeSearch
import com.eignex.klause.backtrack.lp.lpBranchPick
import com.eignex.klause.backtrack.lp.lpFeasibilityPump
import com.eignex.klause.backtrack.lp.lpRoundingProbe
import com.eignex.klause.backtrack.lp.orderRootValues
import com.eignex.klause.backtrack.lp.pickRootComponent
import com.eignex.klause.backtrack.lp.prepareRootComponentOrder
import com.eignex.klause.backtrack.lp.prepareRootComponentTrial
import com.eignex.klause.backtrack.selector.IndomainBest
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpRootPointDisposition
import com.eignex.klause.lp.bounding.LpRootPointObserver
import com.eignex.klause.lp.bounding.LpRootPointStage
import com.eignex.klause.lp.bounding.harvestRootRelaxation
import com.eignex.klause.lp.bounding.linearLowerBound
import com.eignex.klause.lp.bounding.rootLpRelaxationBound
import com.eignex.klause.lp.bounding.shaveObjectiveLb
import com.eignex.klause.lp.bounding.shaveVariableBounds
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveCursor
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.LeafRealResult
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.lp.relaxation.provesUnbounded
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.CpBranching
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationPreparation
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.solver.GapBoundedSearch
import com.eignex.klause.solver.ReseedGuard
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SearchInitializationCancelled
import com.eignex.klause.solver.SlicePausableSearch
import com.eignex.klause.solver.SliceWorkAccounting
import com.eignex.klause.solver.incumbent.IncumbentSubscription
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.lifetimeCancellation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.SingleIntObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.result.UnsatCore
import com.eignex.klause.solver.result.terminationReason
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.search.PreparingSearchComponent
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchModelContinuation
import com.eignex.klause.solver.search.SearchModelDisposition
import com.eignex.klause.solver.search.SearchModelPolicy
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchRun
import com.eignex.klause.solver.search.SearchRunDisposition
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchRunLifecycle
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SearchTraversalPolicy
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.completedSearchSample
import com.eignex.klause.solver.validation.RealCompletionOptimization
import com.eignex.klause.solver.validation.RealOptimizationResult
import com.eignex.klause.solver.validation.RealOptimizationStep
import com.eignex.klause.solver.validation.RealOptimizationStop
import com.eignex.klause.solver.validation.checkPointRestrictions
import com.eignex.klause.solver.validation.exactRealCosts
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.theory.AbsRealCompletion
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import com.eignex.klause.util.workScheduled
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
import kotlin.coroutines.cancellation.CancellationException
import kotlin.math.ceil
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// Paused occurs only in pausable mode.
internal sealed interface StepEvent {
    data class Incumbent(val result: MinimizeResult.WithSample) : StepEvent
    data class Terminal(val result: MinimizeResult) : StepEvent
    data object Paused : StepEvent
}

// Caps admitting a pooled or previous candidate (pin check and real completion), composed with the run's own
// token: it bounds a run with budget to spare whose completion runs away.
private val LP_VERIFY_BUDGET = 100.milliseconds

// Every integer of at most this magnitude converts to a double exactly.
private val EXACT_DOUBLE_INTEGER: BigInt = bigIntOf(1L shl 53)

// Branch-and-bound minimization over the shared SearchRun. Owns the incumbent, the LP-relaxation family (built
// once, so warm starts roll across slices), objective-bound propagation and the stats sink lifecycle.
// runUntilEvent advances to the next incumbent, terminal verdict or, in pausable mode, slice-boundary pause, and
// retains all state so the next call resumes mid-tree.
@Suppress("TooGenericExceptionCaught") // ownership boundaries preserve arbitrary primary and cleanup failures
internal class ResumableMinimize(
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
    private val problem: BakedProblem = solver.problem,
    preparedSession: PropagationSession? = null,
    preparationBudget: SliceBudget? = null,
    private val sink: SolveStatsSink = SolveStatsSink(backend = "backtrack"),
    private val deferredInstallation: Boolean = false,
) : SlicePausableSearch, ReseedGuard, SliceWorkAccounting, GapBoundedSearch {
    override var repaidWork: Long = 0L
        private set

    init {
        val source = problem.semantics.effective
        val envelopeGap = problem.semantics.usesFeasibilityEnvelope && source.optimalityTolerance?.isExact == false
        require(params0.optimalityGap == null || (source.optimalityTolerance?.isExact != true &&
            (source.feasibilityTolerance?.isExact != true || envelopeGap))) {
            "an exact source closes its objective bound exactly"
        }
    }
    private val hasPreparation = preparationBudget != null
    override val canReseed: Boolean
        get() = !preparationPending && clausePrimal?.isDone != false && !rootRoundingPending && !rootLayoutPending &&
            pendingRealLeaf == null && pendingRealResult == null && pendingOptimization == null &&
            (!::run.isInitialized || !(run.learnedPropagationPending || traversal.restartImports.pending))
    override val canContinuePreparation: Boolean get() = clausePrimal?.isDone == false
    private var initialCandidate = initialCandidate
    private var initialPoolVersion = 0L
    private var replaced = false
    private var clauseExchangeEnded = false

    // Unproved leaf coverage cannot become infeasibility or optimality, including under shared cutoffs.
    private var sawIndeterminateLeaf = false
    private var leafResourceStop: TerminationReason? = null

    // The least objective value a leaf approached without attaining. An incumbent at or below it is optimal over those
    // leaves; one above it is not.
    private var unattainedFloor: BigFraction? = null

    // The root LP relaxation's proved objective bound; it raises the bound an optimality-gap terminal reports.
    private var provedRootBound = Double.NEGATIVE_INFINITY
    private var rootBoundHandoffBaseline: Double? = null
    private var rootBoundHandoffFloorCaptured = false

    // Whether a prune relied on an optimality-gap cutoff below the incumbent's own, and the least such cutoff: every
    // point the search left unseen, and every fact it derived from such a prune, holds only below that cutoff.
    override var appliedOptimalityGap = false
        private set
    override var gapFloor = Double.POSITIVE_INFINITY
        private set

    // What exhaustion proved: no point lies below it outside what the search visited.
    override var exhaustionBound = Double.NEGATIVE_INFINITY
        private set

    // LpEngine resolves lpConfig, so this carries the caller's params except the slice cancellation and the
    // enumeration filter. One-shot calls retain their invocation token; resumed calls replace it while keeping a
    // bound lifetime scope.
    private val baseCancellation: ExecutionControl = params0.cancellation
    private var params: BacktrackParams = params0.copy(
        cancellation = runToken(includeSlice = true),
        minHammingDistance = 0,
        recentWindow = 0,
    )

    // Slice control without a coroutine: a re-armable deadline plus the current global token.
    private var globalToken: ExecutionControl = params0.cancellation
    private var slicePause: Cancellation? = null

    // Wall-clock anchor for sizing LP sub-budgets against solveBudgetMillis on the one-shot path, where no slice
    // deadline is armed.
    private val startMark = TimeSource.Monotonic.markNow()

    private var clausePrimal: MonotoneClausePrimal? = null
    private var clausePrimalStarted = false
    private var clausePrimalCandidate: Sample? = null

    // The slice allowance includes LP and propagation work, so costly nodes consume more of a slice; atomic
    // overspend remains as debt against later slices.
    private var leafSearchWork = 0L
    private var installationPropagationWork = 0L
    private var stripEnergyWork = 0L
    private val scopedSearch = rebindable && deferredInstallation
    private var installationWorkAllowance: (() -> Long)? = null
    private var scopedLpWorkEnd = Long.MAX_VALUE
    private val lpWork: Long
        get() = (if (::lpEngine.isInitialized) lpEngine.totalSolveWork() else 0L) +
            sink.lp.standaloneWork + leafSearchWork
    private val slice = SliceBudget(
        {
            sink.search.searchWork + (clausePrimal?.work ?: 0L) +
                (if (::lpEngine.isInitialized) lpEngine.primalSearchWork else 0L)
        },
        { lpWork },
        {
            (if (::cp.isInitialized) session.work else preparedSession?.work ?: installationPropagationWork) +
                (if (::lpEngine.isInitialized) lpEngine.primalPropagationWork else 0L) + stripEnergyWork
        },
        preparationBudget,
        ownsWorkDebt = ownsWorkDebt,
    )

    private fun sliceCancelled(): Boolean = solveCancelled() || (pausable && sliceExpired())

    // Ends the whole run, as opposed to the slice boundary. Root propagation and deductions at retained levels use
    // this token; shared decision assertions add the search context's allowance, and a cut assertion retracts its
    // fresh level before a later slice retries it.
    private fun solveCancelled(): Boolean = if (pausable) globalToken() else baseCancellation()

    // solveCancelled as a token that also states the run's deadline, so a phase it is handed can budget a share of
    // the time left (ExecutionControl.shorten) rather than read a bare predicate as having no time limit at all.
    private fun runEndToken(): ExecutionControl = runToken(includeSlice = false)

    private fun runToken(includeSlice: Boolean): ExecutionControl = object : ExecutionControl() {
        override fun isCancelled(): Boolean = if (includeSlice) sliceCancelled() else solveCancelled()
        override fun deadline() = runDeadline()
        override val accounting get() = if (rebindable && deferredInstallation) globalToken.accounting else null
        override val admission get() = if (rebindable && deferredInstallation) admissionFrom(globalToken) else null
        override val workScheduled get() = baseCancellation.workScheduled()
        override val stopPolling get() = (if (pausable) globalToken else baseCancellation).stopPolling
    }

    private fun runDeadline(): ComparableTimeMark? = (if (pausable) globalToken else baseCancellation).deadline()

    private fun slicePauseReached(): Boolean = slicePause?.isCancelled() == true

    private fun sliceExpired(): Boolean = slice.expired() || slicePauseReached()

    // The run's single verified incumbent. Producers only offer into it, so one admission rule and one
    // strict-improvement test decide what stands; the stamped version tells a producer whether it installed the
    // improvement. rebind replaces it with an empty fragment incumbent.
    private var incumbents = minimizingSampleExchange(problem, params.toleranceCheck)
    private val bestObj: Double get() = incumbents.current()?.objective?.pruningBound ?: Double.POSITIVE_INFINITY
    private var singleObj: SingleIntObjective? = null
    private var discreteObjective = true
    private var objVarBest: Long? = null
    private val externalShared = params.objectiveBoundSupplier != null || params.sharedIncumbents != null
    private var lastExternalCutoff = Double.POSITIVE_INFINITY
    private var observedExternalCutoff: Double? = null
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
        if (params.branchObserver is PooledGuidanceObserver) observedExternalCutoff = bound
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
        owner.own(AutoCloseable { clearOptimization() })
    }

    // Built once and kept across slices, so warm starts roll forward. Always constructed so the linear lower bound
    // runs even with every LP feature off.
    private lateinit var lpEngine: LpEngine
    private var leafSolver: LeafRealSolver? = null
    private var pendingRealLeaf: LpSolveCursor<LeafRealResult>? = null
    private var pendingRealResult: LeafRealResult? = null
    private val rootLpDutyCycle = RootLpDutyCycle()
    private var rootLayoutPending = false

    private fun completeLeaf(
        sample: Sample,
        cancellation: ExecutionControl,
        workLimit: Long = 0L,
    ): LeafRealResult {
        val result = realLeafOwner().solve(sample, cancellation, completionToleranceCheck(), workLimit)
        return checkedLeafResult(sample, result)
    }

    private fun completionToleranceCheck(): ((Sample) -> Boolean)? =
        if (exactObjectiveBoundSupplier?.invoke() != null) null else params.toleranceCheck

    private fun realLeafOwner(): LeafRealSolver = leafSolver ?: LeafRealSolver(
        problem, objective, params.lpPlan.componentSplit, sink.lp,
        solver.lpSolveContext,
        LpPricingOptions(params.zeroObjectivePricing, params.randomSeed ?: 0L),
    ).also {
        resources.own(it)
        resources.own(AutoCloseable {
            val pending = pendingRealLeaf
            pendingRealLeaf = null
            pendingRealResult = null
            pending?.close()
        })
        leafSolver = it
    }

    private fun advanceRealLeaf(sample: Sample): LeafRealResult? {
        pendingRealResult?.let { return it }
        val cursor = pendingRealLeaf ?: realLeafOwner().openSolve(sample, runEndToken(), completionToleranceCheck())
            .also { pendingRealLeaf = it }
        val allowance = slice.remainingLpWork()
        if (allowance == 0L) return null
        return when (val step = cursor.advance(allowance ?: 0L, { !slice.workBounded && sliceExpired() })) {
            LpSolveStep.Paused -> null
            is LpSolveStep.Completed -> {
                pendingRealLeaf = null
                cursor.close()
                checkedLeafResult(sample, step.value).also { pendingRealResult = it }
            }
        }
    }

    // A leaf whose objective reads no real coordinate is completed the way a satisfaction leaf is: an exact search
    // completes a leaf with a disjunction the relaxation leaves undecided. Any completion of such a leaf attains its
    // objective.
    private val integralObjective = objective.realCoefficientValues.all { it == 0.0 }
    private val leafSearch =
        if (integralObjective && problem.requiresRealCompletionSearch()) AbsRealCompletion(problem) else null

    // The leaf after its searches, cached with the pending leaf so a leaf re-entered after a pause is not searched
    // again.
    private var searchedResult: LeafRealResult? = null

    // A leaf whose objective reads a real coordinate and that the leaf LP leaves undecided is minimized exactly over
    // the choices of its real relations (absolute values, finite memberships, choice products, disjunctions,
    // disequalities and strict rows). The optimization runs in rounds charged as leaf search work, and a paused one
    // resumes with the pending leaf.
    private val realCosts =
        if (integralObjective) null else exactRealCosts(objective.realCoefficientValues, problem.numRealVars)
    private val choiceSearch =
        if (realCosts != null && problem.statesRealChoices()) AbsRealCompletion(problem) else null
    private var pendingOptimization: RealCompletionOptimization? = null
    private var stoppedOptimizationLeaf: LeafRealResult? = null

    // Under a tolerance a leaf keeps what its float LP decides: the exact searches run only where acceptance reads the
    // source exactly.
    private val exactLeafSearch: Boolean get() =
        !solver.lpSolveContext.numericalDeductions && !completionToleranceCheck().permitsToleranceOptimum()

    private fun clearOptimization() {
        val pending = pendingOptimization
        pendingOptimization = null
        pending?.close()
    }

    // Whether a leaf's real optimization paused at a slice boundary and resumes with its leaf.
    internal val leafOptimizationPending: Boolean get() = pendingOptimization != null

    // Whether a leaf's completion is under way and the traversal must return to it before anything else.
    private val leafPending: Boolean
        get() = pendingRealLeaf != null || pendingRealResult != null || pendingOptimization != null

    // The leaf after its searches, or null when its optimization paused at a slice boundary.
    private fun searchedLeaf(sample: Sample, real: LeafRealResult): LeafRealResult? {
        if (real === searchedResult) return real
        val costs = realCosts ?: return integralLeaf(sample, real)
        when (real.verdict) {
            LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM, LpVerdict.UNBOUNDED, LpVerdict.INFEASIBLE ->
                return real
            else -> Unit
        }
        val optimization = pendingOptimization
            ?: choiceSearch?.takeIf { exactLeafSearch }?.optimize(sample, costs, solver.lpSolveContext)
                ?.also { pendingOptimization = it }
            ?: return real
        val stop = runEndToken()
        val before = optimization.work
        val step = if (pausable) {
            val allowance = slice.remainingLpWork()
            if (allowance == 0L) return null
            optimization.advance(stop, allowance ?: 0L) { !slice.workBounded && sliceExpired() }
        } else optimization.advance(stop)
        leafSearchWork += optimization.work - before
        val result = (step as? RealOptimizationStep.Completed)?.result ?: return null
        clearOptimization()
        val searched = optimizedLeaf(sample, real, result)
        if (!stop()) {
            val resourceStop = when ((result as? RealOptimizationResult.Undecided)?.stop) {
                RealOptimizationStop.WORK, RealOptimizationStop.PIVOTS -> TerminationReason.BudgetExhausted
                RealOptimizationStop.ALLOCATION, RealOptimizationStop.DIMENSION, RealOptimizationStop.SCALAR ->
                    TerminationReason.RepresentationDeclined
                RealOptimizationStop.TIME -> TerminationReason.Timeout
                RealOptimizationStop.CANCELLED, null -> null
            }
            if (resourceStop != null) {
                leafResourceStop = resourceStop
                stoppedOptimizationLeaf = searched
            }
            cacheSearched(searched)
        }
        return searched
    }

    // The leaf an optimization decided, with each point checked exactly against the source.
    private fun optimizedLeaf(sample: Sample, real: LeafRealResult, result: RealOptimizationResult): LeafRealResult {
        fun completed(reals: List<BigFraction>) =
            sample.copy(reals = DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)

        fun accepted(point: Sample) = verifyRealCoordinates(problem, point) is Verification.Accepted

        // A point without an optimality proof completes the leaf without deciding it.
        fun incomplete(point: Sample, infimum: BigFraction? = null) =
            LeafRealResult(LpVerdict.FEASIBLE, point.reals, point.exactReals, unattainedInfimum = infimum)

        return when (result) {
            RealOptimizationResult.Refuted -> LeafRealResult(LpVerdict.INFEASIBLE, doubleArrayOf())
            is RealOptimizationResult.Optimum -> completed(result.reals).takeIf(::accepted)?.let { point ->
                LeafRealResult(LpVerdict.ATTAINED_OPTIMUM, point.reals, result.reals)
            } ?: real
            is RealOptimizationResult.Unbounded -> {
                val point = completed(result.reals)
                when {
                    !accepted(point) -> real
                    problem.provesUnbounded(objective, point, result.direction) ->
                        LeafRealResult(LpVerdict.UNBOUNDED, point.reals, result.reals, result.direction)
                    else -> incomplete(point)
                }
            }
            is RealOptimizationResult.Undecided -> result.incumbent?.let(::completed)?.takeIf(::accepted)
                ?.let { incomplete(it, result.infimum) } ?: real
        }
    }

    private fun integralLeaf(sample: Sample, real: LeafRealResult): LeafRealResult {
        if (real.verdict != LpVerdict.INDETERMINATE && real.verdict != LpVerdict.CERTIFIED_BOUND) return real
        val search = leafSearch?.takeIf { exactLeafSearch } ?: return real
        val stop = runEndToken()
        val completed = search.complete(sample, stop, null, solver.lpSolveContext)
        leafSearchWork += completed.work
        val searched = when (val result = completed.result) {
            AbsRealCompletion.Result.Refuted -> LeafRealResult(LpVerdict.INFEASIBLE, doubleArrayOf())
            AbsRealCompletion.Result.Undecided -> real
            is AbsRealCompletion.Result.Witness -> {
                val reals = DoubleArray(result.reals.size) { result.reals[it].toDouble() }
                LeafRealResult(LpVerdict.ATTAINED_OPTIMUM, reals, result.reals).takeIf {
                    verifyRealCoordinates(problem, sample.copy(reals = reals, exactReals = result.reals)) is
                        Verification.Accepted
                } ?: real
            }
        }
        if (!stop()) cacheSearched(searched)
        return searched
    }

    private fun cacheSearched(result: LeafRealResult) {
        searchedResult = result
        pendingRealResult = result
    }

    private fun checkedLeafResult(sample: Sample, result: LeafRealResult): LeafRealResult {
        if (problem.factorProjections?.requiresRealSourceCheck != true || result.verdict !in setOf(
                LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM, LpVerdict.UNBOUNDED,
            )
        )
            return result
        val completed = sample.copy(reals = result.reals, exactReals = result.exactReals)
        val tolerated = result.toleranceCompletion &&
            completionToleranceCheck()?.invoke(completed) == true
        return if (tolerated || verifyRealCoordinates(problem, completed) is Verification.Accepted)
            result
        else
            LeafRealResult(LpVerdict.INDETERMINATE, doubleArrayOf())
    }

    // The engine records each node's LP solution here; the descent reads it for variable and value order.
    private val lpHints: LpHints? =
        if (params.lpPlan.branching) {
            LpHints(problem.numIntVars, problem.numBoolVars, params.lpDirectionalGains,
                sink.lp::observeDirectionalBranch, charge = { lpEngine.noteNodeOverhead(it) },
                applyAdvice = params.lpDirectionalAdvice,
                committed = sink.lp::observeCheckedVariableCommit,
                numericalCheckedHistory = !params.lpDirectionalGains && solver.lpSolveContext.numericalDeductions &&
                    problem.numRealVars > 0 && (problem.numIntVars > 0 || problem.numBoolVars > 0))
        } else
            null

    private lateinit var cp: CpSearchComponent
    private val session: PropagationSession get() = cp.session
    private val restart = ConflictCountingRestart(RestartSchedule.from(params))
    private var decisionLimit = minOf(params.maxDecisions, params.maxInstructions ?: Long.MAX_VALUE)
    private lateinit var brancher: BacktrackBrancher
    private lateinit var searchSession: SearchSession
    private lateinit var run: SearchRun
    private var rootExhausted: UnsatCore? = null
    private var rootIsExhausted = false
    private var baseRootExhausted = false
    private var baseRootIndeterminate = false
    private var rootIndeterminate = false
    private var currentAssumptions = params.assumptions
    private val assumptionBinder = RepairAssumptionBinder()
    private var firstRun = true
    private var rootRoundingPending = false
    private var rootRoundingAttempted = false
    private var restartRootTargetsPending = false
    private var treeBudgetExhausted = false
    private val inprocessing = Inprocessing.from(params, sink.search)
    private val learnedMemory = LearnedMemoryMaintenance()
    private val pooledIncumbents = params.pooledIncumbents?.let { IncumbentSubscription(it) }
    private val traversal by lazy(LazyThreadSafetyMode.NONE) { OptimizationTraversalPolicy() }

    // Lazy so it binds the session the engine creates.
    private val boundExchange by lazy { PortfolioBoundExchange(problem, session, params, singleObj) { gapFloor } }

    private var done: MinimizeResult? = null
    private var pendingIncumbent: MinimizeResult.WithSample? = null

    // A leaf whose reals descend without limit, as its completion and checked ray; it ends the run.
    private var unboundedLeaf: Pair<Sample, List<BigFraction>>? = null
    private var closed = false
    override val isDone: Boolean get() = done != null

    // The sink's snapshot reads elapsed time without stopping it, so this is meaningful mid-search.
    override val stats: SolveStats get() = sink.snapshot()

    override val work: Long get() = saturatedAdd(slice.spent(), repairBindingSteps)

    private class RepairBinding(
        val assumptions: Assumptions,
        val decisions: List<SearchDecision>,
        var nextIndex: Int,
    )

    private var repairBinding: RepairBinding? = null
    private var repairBindingSteps = 0L

    override var initialWork: Long = 0L
        private set

    private var installation: Iterator<Unit>? = sequence {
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
        val preparedRoot = if (rebindable && deferredInstallation && preparedSession == null) {
            val preparation = PropagationPreparation(
                problem, runEndToken(), params.propagationCancelFloor, params.pbLearning ?: (problem.numIntVars == 0),
                cumulativeUnarySubsets = problem.numRealVars == 0 && params.useCumulativeUnarySubsets,
                costAware = params.costAwarePropagation,
            )
            var root: PropagationSession? = null
            while (root == null) {
                root = preparation.advance()
                installationPropagationWork = preparation.work
                if (root == null) yield(Unit)
            }
            root
        } else preparedSession
        cp = CpSearchComponent(
            (preparedRoot ?: PropagationSession(
                solver.propagationProjection(params.nativeSat ?: true, problem),
                runEndToken(),
                params.propagationCancelFloor,
                nativeSat = params.nativeSat ?: true,
                pbLearning = params.pbLearning ?: (problem.numIntVars == 0),
                costAware = params.costAwarePropagation,
                cumulativeUnarySubsets = problem.numRealVars == 0 && params.useCumulativeUnarySubsets,
                rebindable = rebindable,
            )).also {
                if (params.integerRowLearning) it.enableIntegerRowLearning()
                if (cutoffRow) it.holdObjectiveCutoff(objective.boolWeightValues, objective.intCoefficientValues)
                // A repair's row rests on its caller's cutoff, which no peer shares.
                if (cutoffRow && rebindable) it.withholdsExports = true
                it.configureArithmeticLearning(params.arithmeticLearningWork, params.arithmeticLearningAllocationBytes)
                it.configureIntegerRowAdmission(params.integerRowAdmission, params.integerRowReuse)
                it.configureFirstIntegerRowSubtree(
                    solver.scopeFirstIntegerRow && !rebindable &&
                        params.integerRowLearning && params.integerRowAdmission,
                )
                it.configureScheduling(params.costAwarePropagation)
            },
            branching = CpBranching.None,
        ).also {
            it.conflictStats = sink.ca
            resources.own(AutoCloseable {
                if (this@ResumableMinimize::run.isInitialized) {
                    run.releasePendingPropagation()
                    traversal.restartImports.release()
                }
                inprocessing?.reset()
                if (::searchSession.isInitialized) searchSession.releaseLearning()
                it.releaseRetainedState()
            })
            resources.own(AutoCloseable {
                try {
                    params.clauseExchange?.onSearchClose(it.session)
                } finally {
                    it.session.sharedLearningMemory = null
                    it.session.sharedLearningPosition = null
                }
            })
            sink.search.propagationWork = { it.session.work }
            sink.search.learning = {
                it.session.learnedLifecycle() + it.session.preparationStatistics() +
                    if (this@ResumableMinimize::run.isInitialized) run.learningAccounting() else emptyMap()
            }
            sink.search.valueOrdering = { it.session.valueOrdering.snapshot() }
            sink.search.rootPropagationWork = { it.session.rootWork }
            sink.search.propagationNanos = { it.session.propagationNanos }
            sink.search.rootPropagationNanos = { it.session.rootPropagationNanos }
        }
        yield(Unit)
        lpEngine = resources.own(
            LpEngine(
                problem, objective, params.lpParams(), sink, solver.lpSolveContext, deferred = true,
                rootPointObserver = params.branchObserver as? LpRootPointObserver,
                scopedSearch = scopedSearch,
                sharedRootLpPoint = solver.sharedRootLpPoint,
                nodeWorkAllowance = {
                    if (scopedSearch) {
                        scopedLpWorkRemaining()
                    } else if (pausable && !preparationPending && externalCutoff().isFinite()) {
                        slice.remainingLpWork()
                    } else
                        null
                },
                rootWorkAllowance = {
                    if (scopedSearch) {
                        scopedLpWorkRemaining()
                    } else if (pausable && !preparationPending) {
                        slice.remainingLpWork()
                    } else
                        null
                },
            ),
        )
        lpEngine.preparation().forEach { yield(Unit) }
        lpEngine.lpHints = lpHints
        lpEngine.hasComponentHintIncumbent = { incumbents.current() != null }
        yield(Unit)
        brancher = BacktrackBrancher(
            session, params, sink, LpGuidedBranching(), nativeConflict = { cp.lastConflict },
            leafColumns = params.leafColumns(session, objective),
            preferCompactDiffnEnds = true,
        ).also {
            cp.propagationObserver = it::onPropagation
            cp.cascadeConflictObserver = it::onCascadeConflict
        }
        yield(Unit)
        searchSession = SearchComponentSet(
            buildList {
                add(cp)
                addAll(params.componentFactory?.invoke().orEmpty().also { components ->
                    components.forEach(resources::ownComponent)
                    cp.useEnforcingPeers(components.filterIsInstance<FiniteFactorEnforcer>()
                        .flatMap { it.enforcingFiniteFactors(problem) }.toSet())
                })
                if (lpEngine.lpRelaxer != null) {
                    lpEngine.cpAdapter.attach(session, feasibility = false)
                    add(lpEngine.propagator)
                }
            },
            branchers = listOf(brancher),
        ).session(
            cancellation = params.cancellation,
            learnedDb = params.sharedLearnedDb(),
            atoms = if (params.integerRowLearning || (rebindable && problem.numIntVars > 0)) {
                SearchAtomRegistry(problem.numBoolVars)
            } else {
                null
            },
        )
        if (params.clauseExchange != null || params.learnedMemoryBytes != null) {
            session.sharedLearningMemory = searchSession::retainedLearningMemory
            session.sharedLearningPosition = searchSession::retainedLearningPosition
        }
        yield(Unit)
        val seeded = if (deferredInstallation) {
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
        cp.rebase()
        if (seeded is PropagationResult.Unsat || session.isUnsatAtRoot || problem.baked is PropagationResult.Unsat) {
            rootExhausted = (problem.baked as? PropagationResult.Unsat)?.let(::coreOf)
            rootIsExhausted = true
            baseRootExhausted = true
        } else {
            var initialized: ComponentResult? = null
            val initializer = deferredRootInitialization()
            while (initialized == null) {
                initialized = initializer.next()
                if (initialized == null) yield(Unit)
            }
            when (initialized) {
                ComponentResult.Consistent -> params.clauseExchange?.onSearchStart(session)
                is ComponentResult.Conflict -> {
                    rootExhausted = null
                    rootIsExhausted = true
                    baseRootExhausted = true
                }
                ComponentResult.Indeterminate -> {
                    rootIndeterminate = true
                    baseRootIndeterminate = true
                }
            }
        }
        if (!deferredInstallation) checkInitialization()
        run = searchSession.openRun(problem.numBoolVars, traversal).also {
            it.recordComponentStops = params.onEvent != null
            it.onChargedDecision = lpHints?.chargedDecisionReceipt(params.cancellation)
            it.excludeModelAtRoot = ::excludeModelByObjectiveBound
        }
        initialWork = slice.spent()
    }.iterator()

    internal fun inheritPreparationBudget(preparation: SliceBudget) {
        check(installation == null)
        slice.inheritPreparation(preparation)
    }

    override val preparationPending: Boolean get() = !closed && (installation != null || rootLayoutPending)

    internal val repairInstalled: Boolean get() = installation == null

    private fun deferredRootInitialization() = searchSession.prepareInitialization { component, context ->
        if (deferredInstallation && component === cp) {
            cp.prepareInitialization(context)
        } else if (deferredInstallation && component is PreparingSearchComponent) {
            component.prepareInitialization(context)
        } else {
            sequence { yield(component.initialize(context)) }.iterator()
        }
    }

    internal fun prepareRepair(stop: ExecutionControl, allowance: Long): Long {
        check(rebindable && deferredInstallation && !closed)
        globalToken = stop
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

    internal fun advanceInstallation(): Boolean {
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
        if (!deferredInstallation) {
            try {
                while (!advanceInstallation()) checkInitialization()
            } catch (failure: Throwable) {
                closeAfter(failure)
                throw failure
            }
        }
    }

    private fun checkInitialization() {
        if (pausable && ((::cp.isInitialized && session.fixpointCancelled) || solveCancelled())) {
            throw SearchInitializationCancelled(stats, work)
        }
    }

    override fun runSliceWithPause(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        repaidWork = 0L
        done?.let { return it }
        check(!closed) { "search is closed" }
        if (pause.isCancelled()) return null
        globalToken = (baseCancellation.lifetimeCancellation() or global).bindStopControl()
        if (!(run.learnedPropagationPending || traversal.restartImports.pending)) guideByClausePrimalCandidate()
        if (!rootIsExhausted) {
            val admitted = slice.begin(sliceMillis, sliceNodes)
            repaidWork = slice.repaidWork
            if (!admitted) return null
            if (scopedSearch && sliceNodes >= 0L) {
                // Repeated optional LP passes must leave traversal work in the private grant.
                val lpNodes = (sliceNodes / 2L).coerceAtMost(Long.MAX_VALUE / LP_WORK_PER_NODE)
                scopedLpWorkEnd = saturatedAdd(lpWork, lpNodes * LP_WORK_PER_NODE)
            }
        }
        rootRoundingAttempted = false
        clauseExchangeEnded = false
        // A counted budget only means something if the search polls on a counted cadence: the run stops
        // where it polls, and the default cadence is tuned by elapsed time, so the pause would land on a
        // different node on a faster machine and every counter downstream would follow.
        run.fixedCancellationCadence = slice.workBounded
        slicePause = pause.takeUnless { it === Cancellation.Never }
        try {
            if (rebindable) externalCutoff()
            while (true) {
                when (val e = runUntilEvent()) {
                    is StepEvent.Incumbent -> onIncumbent(e.result)

                    is StepEvent.Terminal -> return e.result

                    StepEvent.Paused -> {
                        if (!clauseExchangeEnded) {
                            if (sliceCancelled())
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
            slicePause = null
        }
    }

    private fun scopedLpWorkRemaining(): Long? {
        installationWorkAllowance?.let { return it() }
        val remaining = slice.remainingLpWork(reserveNodes = 1L) ?: return null
        return minOf(remaining, (scopedLpWorkEnd - lpWork).coerceAtLeast(0L))
    }

    internal fun replacingObjective(next: LinearObjective, freshParams: BacktrackParams): ResumableMinimize {
        check(!replaced) { "search has been replaced" }
        val sample = incumbents.current()?.assignment?.let {
            Sample.fromOwned(it.bools, it.ints)
        }
        val root = solver.problem.conditionedRoot(freshParams.assumptions, freshParams.cancellation)
        val replacement = ResumableMinimize(
            solver,
            next,
            freshParams,
            pausable,
            ownsWorkDebt = ownsWorkDebt,
            initialCandidate = sample,
            problem = root,
        )
        try {
            if (freshParams.cancellation()) throw CancellationException("objective replacement cancelled")
            replaced = true
            close()
        } catch (primary: Throwable) {
            replacement.closeAfter(primary)
            throw primary
        }
        return replacement
    }

    override fun close() {
        if (closed) return
        closed = true
        installation = null
        repairBinding = null
        lpHints?.resetScope()
        resources.close()
    }

    // A lazy sequence can be abandoned while suspended, so it must not carry native factors across a yield.
    internal fun releaseForSequenceYield() {
        check(!closed) { "search is closed" }
        var failure: Throwable? = null
        try {
            lpEngine.releasePersistentSolvers()
        } catch (closeFailure: Throwable) {
            failure = closeFailure
        }
        try {
            leafSolver?.releaseSolvers()
        } catch (closeFailure: Throwable) {
            failure?.addSuppressed(closeFailure) ?: run { failure = closeFailure }
        }
        failure?.let { throw it }
    }

    private fun closeAfter(failure: Throwable) {
        if (closed) return
        closed = true
        installation = null
        repairBinding = null
        lpHints?.resetScope()
        resources.closeAfter(failure)
    }

    // LNS repair: asserts new fragment assumptions above the stable root and resets the fragment incumbent, while
    // atom names, LP warm starts and the cutoff row's bound survive. The caller keeps the cutoff non-increasing, so
    // the row stays valid in every later binding; what was learned under the previous binding retires with it.
    fun rebind(assumptions: Assumptions, decisionBudget: Long) {
        globalToken = baseCancellation.lifetimeCancellation()
        startRebind(assumptions)
        if (!baseRootExhausted && !baseRootIndeterminate) {
            val desired = assumptionsToDecisions(assumptions)
            val start = assumptionBinder.prepare(searchSession, desired, forceReset = session.fixpointCancelled,
                keptLevel = bindingKeptLevel())
            endBindingScope()
            var status: ComponentResult = ComponentResult.Consistent
            for (index in start until desired.size) {
                status = assumptionBinder.pushOne(searchSession, desired[index])
                if (status !is ComponentResult.Consistent) break
            }
            if (status is ComponentResult.Consistent) status = searchSession.propagate()
            applyBindingResult(status)
        }
        finishRebind(decisionBudget)
    }

    internal fun advanceRepairBinding(assumptions: Assumptions, decisionBudget: Long, allowance: Long): Boolean {
        check(rebindable && deferredInstallation && repairInstalled && !closed)
        val live = baseCancellation.lifetimeCancellation()
        globalToken = live
        if (live()) return false
        val before = work
        val binding = repairBinding?.takeIf { it.assumptions === assumptions } ?: run {
            startRebind(assumptions)
            if (baseRootExhausted || baseRootIndeterminate) {
                repairBinding = null
                finishRebind(decisionBudget)
                return true
            }
            val decisions = assumptionsToDecisions(assumptions)
            val start = assumptionBinder.prepare(searchSession, decisions, forceReset = session.fixpointCancelled,
                keptLevel = bindingKeptLevel())
            endBindingScope()
            RepairBinding(assumptions, decisions, start).also { repairBinding = it }
        }
        fun spent() = allowance >= 0L && work - before >= allowance
        while (binding.nextIndex < binding.decisions.size) {
            if (live() || spent()) return false
            // A logical grant stops at pin boundaries; one pin's propagation finishes under the live stop policy.
            val result = assumptionBinder.pushOne(searchSession, binding.decisions[binding.nextIndex])
            repairBindingSteps++
            if (result is ComponentResult.Indeterminate && (live() || session.fixpointCancelled)) {
                return false
            }
            if (result !is ComponentResult.Consistent) {
                applyBindingResult(result)
                repairBinding = null
                finishRebind(decisionBudget)
                return true
            }
            binding.nextIndex++
        }
        if (live() || (binding.decisions.isNotEmpty() && spent())) return false
        val finalResult = searchSession.propagate()
        repairBindingSteps++
        if (finalResult is ComponentResult.Indeterminate && (live() || session.fixpointCancelled)) {
            return false
        }
        applyBindingResult(finalResult)
        repairBinding = null
        finishRebind(decisionBudget)
        return true
    }

    private fun startRebind(assumptions: Assumptions) {
        check(rebindable) { "search is not rebindable" }
        check(!closed) { "search is closed" }
        check(repairInstalled) { "repair search is not installed" }
        slice.begin(Long.MAX_VALUE, -1L)
        val pending = pendingRealLeaf
        pendingRealLeaf = null
        pendingRealResult = null
        clearOptimization()
        pending?.close()
        traversal.restartImports.abandon()
        lpHints?.resetScope()
        lpEngine.resetComponentFragmentEvidence()
        currentAssumptions = assumptions
        rootIsExhausted = baseRootExhausted
        rootIndeterminate = baseRootIndeterminate
        rootExhausted = if (baseRootExhausted) (problem.baked as? PropagationResult.Unsat)?.let(::coreOf) else null
        // The binder may pop the level the row last ran at, so the row re-runs at the new conditioned root before
        // anything relies on its fixpoint there.
        if (cutoffRow) {
            cutoffRowPending = true
            lpEngine.heldObjectiveCutoff = Double.NaN
        }
    }

    private fun applyBindingResult(result: ComponentResult) {
        when (result) {
            ComponentResult.Consistent -> {
                params.clauseExchange?.onSearchStart(session)
                rootIsExhausted = false
                rootIndeterminate = false
            }
            is ComponentResult.Conflict -> {
                rootIsExhausted = true
                rootExhausted = null
            }
            ComponentResult.Indeterminate -> {
                rootIndeterminate = true
            }
        }
    }

    // Shared and native levels of the binding top while a binding conditions learning, else -1.
    private var bindingSharedTop = -1
    private var bindingNativeTop = -1

    // The highest shared level whose native level lies below the binding top. Retracting to it removes every fact a
    // row learned under the binding, or a reason that skipped the binding's facts, could have produced.
    private fun bindingKeptLevel(): Int {
        if (bindingSharedTop < 0) return Int.MAX_VALUE
        var level = bindingSharedTop
        while (level > 0 && cp.nativeLevelOf(level) >= bindingNativeTop) level--
        return level
    }

    // Everything learned from here on holds only under the binding just asserted: analysis drops the binding's facts,
    // and the session withholds its exports until the binding ends. A binding that put no native level above the
    // root conditions nothing, and its learning stays global as it always was.
    private fun beginBindingScope() {
        val sharedTop = searchSession.decisionLevel
        if (sharedTop == 0) return
        val nativeTop = cp.nativeLevelOf(sharedTop)
        if (nativeTop <= cp.nativeLevelOf(0)) return
        bindingSharedTop = sharedTop
        bindingNativeTop = nativeTop
        session.beginBindingScope(nativeTop)
        searchSession.beginBindingScope()
        session.withholdsExports = true
    }

    // The binder has retracted to [bindingKeptLevel], so no row learned under the binding is still a reason.
    private fun endBindingScope() {
        if (bindingSharedTop < 0) return
        check(searchSession.decisionLevel <= bindingKeptLevel())
        bindingSharedTop = -1
        bindingNativeTop = -1
        session.endBindingScope()
        searchSession.endBindingScope()
        // An LP nogood still pending was found under the ended binding, and draining it later would scope it to the
        // next binding or admit it outside any. Dropping it loses only that clause.
        lpEngine.lpNogoods?.drain()
        session.withholdsExports = cutoffRow
    }

    private fun finishRebind(decisionBudget: Long) {
        decisionLimit = decisionBudget
        run.resetAtCurrentLevel()
        if (!rootIsExhausted && !rootIndeterminate) beginBindingScope()
        inprocessing?.reset()
        learnedMemory.reset()
        firstRun = true
        rootBoundHandoffBaseline = null
        rootBoundHandoffFloorCaptured = false
        rootRoundingPending = false
        rootLayoutPending = false
        restartRootTargetsPending = false
        lpEngine.discardRootLayoutPreparation()
        lpEngine.resetRootBoundSearch()
        lpEngine.rootRoundingWarmStart = null
        lpEngine.rootRoundingInterrupted = false
        lpEngine.clearRootPrimalTargets()
        treeBudgetExhausted = false
        incumbents = minimizingSampleExchange(problem, params.toleranceCheck)
        objVarBest = null
        lastObjBoundAsserted = null
        lastOpenCutoff = null
        done = null
        pendingIncumbent = null
        unboundedLeaf = null
        sawIndeterminateLeaf = false
        leafResourceStop = null
        stoppedOptimizationLeaf = null
        unattainedFloor = null
    }

    fun runUntilEvent(): StepEvent {
        try {
            done?.let { return StepEvent.Terminal(it) }
            check(!closed) { "search is closed" }
            if (rootIsExhausted) return terminal(terminalExhausted(rootExhausted))
            if (rootIndeterminate) return terminal(terminalUndecided())
            if (leafPending) return traversalEvent()
            if (run.learnedPropagationPending || traversal.restartImports.pending) {
                if (treeBudgetExhausted) return terminal(terminalBudget())
                return traversalEvent()
            }
            if (!clausePrimalStarted) {
                clausePrimalStarted = true
                if (!rebindable && initialCandidate == null && externalCutoff() == Double.POSITIVE_INFINITY) {
                    val remaining = runDeadline()?.let {
                        (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds
                    } ?: params.solveBudgetMillis ?: 10_000L
                    clausePrimal = MonotoneClausePrimal.create(
                        solver, objective, params, runEndToken(), minOf(remaining / 2L, 5_000L).coerceAtLeast(0L),
                    )?.also { resources.own(it) }
                    if (clausePrimal != null) sink.search.clausalPrimalStarts++
                }
            }
            clausePrimal?.let { primal ->
                if (clausePrimalCandidate == null) {
                    val millis = if (params.cancellation.workScheduled()) {
                        Long.MAX_VALUE
                    } else {
                        slice.deadline?.let {
                            (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds.coerceAtLeast(0L)
                        } ?: 5_000L
                    }
                    clausePrimalCandidate = primal.advance(millis, if (pausable) slice.remainingNodes() else -1L)
                    sink.search.clausalPrimalTrials = primal.trials
                    sink.search.clausalPrimalModels = primal.models
                    sink.search.clausalPrimalProposals = primal.proposals
                    sink.search.clausalPrimalRejected = primal.rejected
                    sink.search.clausalPrimalInfeasible = primal.infeasible
                    sink.search.clausalPrimalIncomplete = primal.incomplete
                }
                guideByClausePrimalCandidate()
                if (!primal.isDone && pausable && sliceCancelled()) return StepEvent.Paused
                if (primal.isDone) primal.close()
            }
            if (firstRun) {
                val initial = firstRunWork()
                if (!rootLayoutPending) firstRun = false
                initial?.let {
                    return StepEvent.Incumbent(it.withSourceSemantics(problem.semantics))
                }
                if (rootIsExhausted) return terminal(terminalExhausted(rootExhausted))
                if (rootLayoutPending) return StepEvent.Paused
            } else if (rootRoundingPending && !rootRoundingAttempted) {
                rootPrimalWork(rootLpBudget())?.let {
                    return StepEvent.Incumbent(it.withSourceSemantics(problem.semantics))
                }
            }
            if (rootRoundingPending) {
                slice.charge()
                if (lpEngine.rootRoundingQueryPaused || sliceExpired()) return StepEvent.Paused
            }
            unboundedLeaf?.let { return terminal(terminalUnbounded(it)) }
            if (treeBudgetExhausted) return terminal(terminalBudget())
            return traversalEvent()
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        }
    }

    private fun traversalEvent(): StepEvent {
        val e = run.next()
        if (run.hasUnresolvedModels) sawIndeterminateLeaf = true
        return when (e) {
            is SearchRunEvent.Satisfied -> {
                unboundedLeaf?.let { return terminal(terminalUnbounded(it)) }
                val incumbent = checkNotNull(pendingIncumbent)
                pendingIncumbent = null
                StepEvent.Incumbent(incumbent.withSourceSemantics(problem.semantics))
            }

            SearchRunEvent.Exhausted -> terminal(terminalExhausted(null))

            SearchRunEvent.Paused -> StepEvent.Paused

            is SearchRunEvent.Indeterminate -> when {
                sawIndeterminateLeaf -> {
                    val incumbent = pendingIncumbent
                    pendingIncumbent = null
                    if (incumbent != null)
                        StepEvent.Incumbent(incumbent.withSourceSemantics(problem.semantics))
                    else
                        terminal(terminalExhausted(null))
                }

                pausable && sliceCancelled() -> StepEvent.Paused

                // A component that could not decide its part ends the run incomplete, not out of budget.
                e == SearchRunEvent.Indeterminate.Component -> terminal(terminalUndecided())

                else -> terminal(terminalBudget())
            }
        }
    }

    private fun terminal(result: MinimizeResult): StepEvent {
        val qualified = result.withSourceSemantics(problem.semantics)
        done = qualified
        if (!rebindable) {
            close()
            val finalStats = qualified.stats.copy(lp = sink.lp.snapshot())
            done = when (qualified) {
                is MinimizeResult.Optimal -> qualified.copy(stats = finalStats)
                is MinimizeResult.BestFound -> qualified.copy(stats = finalStats)
                is MinimizeResult.Infeasible -> qualified.copy(stats = finalStats)
                is MinimizeResult.Unknown -> qualified.copy(stats = finalStats)
                is MinimizeResult.Unbounded -> qualified.copy(stats = finalStats)
            }
        }
        return StepEvent.Terminal(checkNotNull(done))
    }

    private fun terminalExhausted(core: UnsatCore?): MinimizeResult {
        val reason = (run.componentStop?.stopCause ?: searchSession.executionControls.stopCause)?.terminationReason()
            ?: leafResourceStop ?: TerminationReason.Unsupported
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
            b != null && unresolved ->
                MinimizeResult.BestFound(b.assignment, b.objective.display, reason, stats)

            unresolved -> MinimizeResult.Unknown(reason, stats)

            externalShared && b != null ->
                MinimizeResult.BestFound(b.assignment, b.objective.display, TerminationReason.SearchExhausted, stats)

            externalShared -> MinimizeResult.Unknown(TerminationReason.SearchExhausted, stats)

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
        val stats = sink.snapshot()
        val b = incumbents.current()
        return if (b != null) {
            MinimizeResult.BestFound(b.assignment, b.objective.display, reason, stats)
        } else {
            MinimizeResult.Unknown(reason, stats)
        }
    }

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
        val stats = sink.snapshot()
        val b = incumbents.current()
        return if (b != null) {
            MinimizeResult.BestFound(b.assignment, b.objective.display, reason, stats)
        } else {
            MinimizeResult.Unknown(reason, stats)
        }
    }

    // Exhausted iff the bound empties the root, proving the incumbent optimal.
    private fun assertObjectiveBoundAtRoot(): SearchRunDisposition {
        if (singleObj == null && cutoffRow) return tightenCutoffRowAtRoot()
        return if (assertObjectiveVarBoundAtRoot()) SearchRunDisposition.Exhausted else SearchRunDisposition.Continue
    }

    private fun assertObjectiveVarBoundAtRoot(): Boolean {
        val selected = singleObj ?: return false
        val objectiveVar = selected.varId
        val b = objVarBest ?: return false
        val ascending = selected.ascending
        val threshold = if (ascending) b - 1 else b + 1
        if (threshold == lastObjBoundAsserted) return false
        lastObjBoundAsserted = threshold
        return session.assertObjectiveBound(objectiveVar, threshold, atMost = ascending) is PropagationResult.Unsat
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
            lpEngine.heldObjectiveCutoff = Double.NaN
            cutoffRowPending = true
            return if (pausable) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
        }
        cutoffRowPending = false
        if (result is PropagationResult.Unsat) return SearchRunDisposition.Exhausted
        // From the incumbent's objective value on, every node already fails the row, so the domain-sum prune would
        // repeat it.
        val refuted = target + BIG_ONE + bigIntOf(objective.constant)
        lpEngine.heldObjectiveCutoff = if (refuted.abs() <= EXACT_DOUBLE_INTEGER) refuted.toDouble() else Double.NaN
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

    // A shared incumbent better than the row's bound enters the row at the search root, where no open level holds a
    // deduction made under the old bound; a row whose fixpoint was cut re-runs there too. A repair takes its
    // binding's cutoff here, at the binding's conditioned root: the levels below hold only its assumptions and
    // deductions made under a bound no tighter than the new one, which stay valid under it. Exhausted iff it empties
    // the root.
    private fun followCutoffRowAtRoot(): SearchRunDisposition {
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
            if (!bestObj.isFinite() || bestObj < Long.MIN_VALUE.toDouble() || bestObj >= 9223372036854775808.0) {
                return false
            }
            val candidate = bestObj.toLong()
            if (candidate.toDouble() != bestObj) return false
            candidate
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

    private fun guideByClausePrimalCandidate() {
        val proposal = clausePrimalCandidate ?: return
        clausePrimalCandidate = null
        if (guideBy(proposal)) sink.search.clausalPrimalAccepted++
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
    // on the first engine step so the live cancellation gates the LP solves; the root LP work is time-boxed by
    // rootLpBudget. Interrupted rounding retains its basis for later slices.
    private fun firstRunWork(): MinimizeResult.WithSample? {
        if (!hasPreparation && !rootLayoutPending) sink.start()
        return firstRunWorkBody()
    }

    private fun revalidateInitialCandidate(): MinimizeResult.WithSample? {
        val sample = initialCandidate ?: return null
        initialCandidate = null
        val token = if (params.cancellation.workScheduled())
            params.cancellation else
            params.cancellation or ExecutionControl.after(LP_VERIFY_BUDGET)
        // A pooled point this run cannot adopt still guides its first dive.
        val accepted = engineLeaf(sample, token) ?: return null.also { if (!token()) guideBy(sample) }
        return recordIfImproving(accepted, objective.evaluate(accepted), startingWitness = !rebindable)
    }

    // A sample whose discrete part an engine already propagated outside this run's assumptions: only those pins and
    // the real completion remain. A checked ray is kept in unboundedLeaf. Null, with the reason given to onDecline,
    // when either refuses it or the token stops it.
    private fun engineLeaf(sample: Sample, token: ExecutionControl, onDecline: (String) -> Unit = {}): Sample? {
        fun decline(outcome: String): Sample? {
            onDecline(if (token()) "CANCELLED" else outcome)
            return null
        }
        if (params.componentFactory != null) return decline("EXTRA_COMPONENTS")
        if (token()) return decline("CANCELLED")
        if (sample.numBoolVars != problem.numBoolVars || sample.numIntVars != problem.numIntVars) {
            return decline("INVALID_COORDINATES")
        }
        if (checkPointRestrictions(sample, currentAssumptions, token) != null) return decline("PINS_REJECTED")
        val leaf = if (problem.numRealVars == 0)
            sample else {
            val real = completeLeaf(sample, token)
            val completed = sample.copy(reals = real.reals, exactReals = real.exactReals)
            when (real.verdict) {
                LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM -> completed

                LpVerdict.UNBOUNDED -> {
                    if (!token()) unboundedLeaf = completed to checkNotNull(real.direction)
                    return decline("REAL_UNBOUNDED")
                }

                else -> return decline("REAL_${real.verdict.name}")
            }
        }
        return if (token()) decline("CANCELLED") else leaf
    }

    private fun firstRunWorkBody(): MinimizeResult.WithSample? {
        rootLayoutPending = false
        if (scopedSearch) {
            // The traversal's node LP reads the rebound trail. The source-root primal owners have
            // their own assumptions and allowance, so a private scope has no use for those owners.
            rootLayoutPending = !lpEngine.prepareRootLayout(runEndToken(), runToken(includeSlice = true))
            return null
        }
        if (initialCandidate == null && pausable && !rebindable && externalShared &&
            restart.schedule === NoRestartSchedule
        ) {
            params.pooledIncumbents?.current()?.takeIf { it.version > initialPoolVersion }?.let {
                initialPoolVersion = it.version
                initialCandidate = it.assignment
            }
        }
        revalidateInitialCandidate()?.let {
            lpEngine.discardRootLayoutPreparation()
            if (applyObjectiveBound() == SearchRunDisposition.Exhausted) rootIsExhausted = true
            return it
        }
        if (unboundedLeaf != null) return null
        rootLayoutPending = !lpEngine.prepareRootLayout(runEndToken(),
            if (pausable) params.cancellation else ExecutionControl.Never)
        if (rootLayoutPending) return null
        val rootToken = rootLpBudget()
        val admissionStarted = if (lpEngine.lpRelaxer != null || lpEngine.retainedRootEnabled) {
            TimeSource.Monotonic.markNow()
        } else
            null
        var admissionOutcome = "DUTY_SKIPPED"
        if (rootLpDutyCycle.allows(lpEngine.totalSolveWork())) {
            val before = lpEngine.totalSolveWork()
            admissionOutcome = if (initRootLp(rootToken)) "QUERIED" else "RELAXER_DECLINED"
            rootLpDutyCycle.record(before, lpEngine.totalSolveWork())
        }
        admissionStarted?.let {
            sink.lp.observePrimalPhase("ROOT_ADMISSION", admissionOutcome, it.elapsedNow().inWholeNanoseconds)
        }
        // Objective shaving: each raise is proved by the LP and propagation.
        if (lpEngine.params.lpPlan.objectiveShaving) {
            singleObj?.let { obj ->
                lpEngine.shaveObjectiveLb(obj.varId, obj.ascending, rootToken)?.let { lb ->
                    session.implyIntAtLeast(obj.varId, lb)
                }
            }
        }
        // Variable shaving: each tightening is proved by the LP and propagation.
        if (lpEngine.params.lpPlan.variableShaving) {
            for (sb in lpEngine.shaveVariableBounds(rootToken)) {
                session.implyIntAtLeast(sb.varId, sb.lo)
                session.implyIntAtMost(sb.varId, sb.hi)
            }
        }
        if (singleObj?.let { applyStripEnergyFloor(it.varId) } is PropagationResult.Unsat) {
            rootIsExhausted = true
            return null
        }
        boundExchange.applySharedFloor()
        // Publish the root floor (post-shaving) so peers see the bound this arm proved up front.
        boundExchange.publishFloor()
        // Exchange globally-valid level-0 variable tightenings: import peers' first, then publish this
        // arm's (root propagation + shaving), before any incumbent-relative fixing runs.
        boundExchange.importGlobalVarBounds()
        boundExchange.publishGlobalVarBounds()
        rootPrimalWork(rootToken)?.let { return it }
        if (rootRoundingPending) return null
        if (lpEngine.params.lpPlan.lbTreeSearch && lpEngine.lpRelaxer != null && params.componentFactory == null) {
            val before = lpEngine.primalSearchWork
            val seed = lpEngine.lbTreeSearch(objective, rootToken, currentAssumptions, params.toleranceCheck,
                complete = ::completeLeaf, nodeBudget = params.nodeBudget)
            treeBudgetExhausted = lpEngine.primalSearchWork > before && params.nodeBudget?.exhausted() == true
            if (seed != null && !params.cancellation()) {
                recordIfImproving(seed.sample, objective.evaluate(seed.sample))?.let { return it }
            }
        }
        return null
    }

    private fun applyStripEnergyFloor(objectiveVar: Int): PropagationResult? {
        val workBefore = stripEnergyWork
        val floor = lpEngine.stripEnergyFloor(session, params.cancellation) { visits ->
            stripEnergyWork = saturatedAdd(stripEnergyWork, visits)
        }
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

    private fun rootPrimalWork(rootToken: ExecutionControl): MinimizeResult.WithSample? {
        rootRoundingAttempted = true
        if (!lpEngine.params.lpPlan.probe || lpEngine.lpRelaxer == null) {
            rootRoundingPending = false
            lpEngine.rootRoundingWarmStart = null
            return null
        }
        if (handoffRootBound()) return null
        if (handoffRootTargets(rootToken)) return null
        var installed: MinimizeResult.WithSample? = null

        // A rounding is a leaf of this arm's propagation; the first one to improve the incumbent stops the heuristic.
        fun accept(proposal: Sample): Sample? {
            val started = TimeSource.Monotonic.markNow()
            var outcome = "IMPROVING"
            try {
                val leaf = engineLeaf(proposal, rootToken) { outcome = it } ?: return null
                installed = recordIfImproving(leaf, objective.evaluate(leaf))
                if (installed == null) outcome = if (rootToken()) "CANCELLED" else "NON_IMPROVING"
                return leaf.takeIf { installed != null }
            } finally {
                sink.lp.observePrimalPhase("PRIMAL_PROPOSAL", outcome, started.elapsedNow().inWholeNanoseconds)
            }
        }
        val initial = if (problem.numRealVars > 0) params.pooledIncumbents?.current()?.assignment else null
        val rounded = lpEngine.lpRoundingProbe(objective, rootToken, initial = initial, accept = ::accept)
        lpEngine.continuedRootLowerBound?.let(::publishRootLpBound)
        if (handoffRootBound(afterQuery = true)) return installed
        rootRoundingPending = rounded == null && canResumeRootRounding()
        if (rootRoundingPending) return null
        lpEngine.rootRoundingWarmStart = null
        if (rounded == null) lpEngine.lpFeasibilityPump(objective, rootToken, initial = initial, accept = ::accept)
        return installed
    }

    private fun handoffRootBound(afterQuery: Boolean = false): Boolean {
        val plan = lpEngine.params.lpPlan
        if (!pausable || decisionLimit <= 0L || problem.numRealVars != 0 || plan.componentOwnership ||
            plan.lbTreeSearch || !lpEngine.ordinaryRootHandoffActive ||
            !lpEngine.rootRoundingQueryPaused || lpEngine.measuredRootLowerBound == null
        ) return false
        val defer = lpEngine.deferRootHandoff(afterQuery)
        if (!rootBoundHandoffFloorCaptured) return false
        val baseline = rootBoundHandoffBaseline ?: return false
        val lower = lpEngine.measuredRootLowerBound ?: return false
        if (!baseline.isFinite() || ceil(lower) <= ceil(baseline)) return false
        if (defer) {
            sink.lp.observePrimalPhase("PRIMAL_CONTINUATION", "PROGRESS_DEFERRED", 0L)
            return false
        }
        // A checked global bound survives retirement of its unfinished numerical cursor.
        rootRoundingPending = false
        lpEngine.handoffRootBoundSearch()
        sink.lp.observePrimalPhase("PRIMAL_CONTINUATION", "BOUND_SEARCH_HANDOFF", 0L)
        return true
    }
    private fun handoffRootTargets(rootToken: ExecutionControl): Boolean {
        val plan = lpEngine.params.lpPlan
        val declined = when {
            !pausable -> LpRootPointDisposition.NOT_PAUSABLE
            decisionLimit <= 0L -> LpRootPointDisposition.NO_DECISIONS
            problem.numRealVars != 0 -> LpRootPointDisposition.REAL_VARIABLES
            !plan.branching -> LpRootPointDisposition.BRANCH_DISABLED
            plan.lbTreeSearch -> LpRootPointDisposition.TREE_SEARCH
            !lpEngine.retainedRootEnabled -> LpRootPointDisposition.NOT_RETAINED
            else -> null
        }
        if (declined != null) {
            if (lpEngine.rootPointObservationEnabled) {
                lpEngine.observeRootPoint(LpRootPointStage.HANDOFF, declined)
            }
            return false
        }
        val pending = lpEngine.rootRoundingWarmStart ?: run {
            if (lpEngine.rootPointObservationEnabled) {
                lpEngine.observeRootPoint(LpRootPointStage.HANDOFF, LpRootPointDisposition.NO_GUIDANCE)
            }
            return false
        }
        if (pending.primal == null) {
            lpEngine.retainRootPartialPrimalGuidance(pending.relaxation, rootToken)
        }
        val guide = lpEngine.rootRoundingWarmStart ?: run {
            if (lpEngine.rootPointObservationEnabled) {
                lpEngine.observeRootPoint(LpRootPointStage.HANDOFF, LpRootPointDisposition.NO_GUIDANCE)
            }
            return false
        }
        if (guide.primal == null) {
            if (lpEngine.rootPointObservationEnabled) {
                lpEngine.observeRootPoint(LpRootPointStage.HANDOFF, LpRootPointDisposition.NO_POINT,
                    guide.relaxation.model)
            }
            return false
        }
        if (rootToken()) {
            if (lpEngine.rootPointObservationEnabled) {
                lpEngine.observeRootPoint(LpRootPointStage.HANDOFF, LpRootPointDisposition.CANCELLED,
                    guide.relaxation.model, guide.primal)
            }
            return false
        }
        if (lpEngine.rootPrimalTargets?.coordinates !== guide.primal &&
            !lpEngine.retainRootPrimalTargets(rootToken)
        )
            return false
        if (lpEngine.prepareRootComponentTrial(objective, rootToken)) {
            if (lpEngine.rootPointObservationEnabled) {
                lpEngine.observeRootPoint(LpRootPointStage.HANDOFF, LpRootPointDisposition.COMPONENT_TRIAL,
                    guide.relaxation.model, guide.primal)
            }
            return false
        }
        if (rootToken()) {
            if (lpEngine.rootPointObservationEnabled) {
                lpEngine.observeRootPoint(LpRootPointStage.HANDOFF, LpRootPointDisposition.CANCELLED,
                    guide.relaxation.model, guide.primal)
            }
            return false
        }
        rootRoundingPending = false
        lpEngine.rootRoundingInterrupted = false
        lpEngine.rootRoundingWarmStart = null
        sink.lp.observePrimalPhase("PRIMAL_CP_GUIDANCE", "SEARCH_HANDOFF", 0L)
        if (lpEngine.rootPointObservationEnabled) {
            lpEngine.observeRootPoint(LpRootPointStage.HANDOFF, LpRootPointDisposition.HANDED_OFF,
                guide.relaxation.model, guide.primal, auxiliary = guide.auxiliaryPoint,
                partial = guide.knownColumns != null)
        }
        return true
    }

    private fun canResumeRootRounding(): Boolean {
        val plan = lpEngine.params.lpPlan
        val outcome = when {
            !pausable -> "NOT_PAUSABLE"
            !lpEngine.rootRoundingInterrupted -> "NOT_INTERRUPTED"
            solveCancelled() -> "RUN_CANCELLED"
            !(plan.rootBudgetFraction <= 0.0 ||
                !lpEngine.workSpentExceeds(plan.rootMaxWork, sink.lp.standaloneWork)) -> "ROOT_WORK_SPENT"
            lpEngine.lpWorkAllowanceSpent(sink.lp.standaloneWork) -> "LP_WORK_SPENT"
            else -> "PENDING"
        }
        sink.lp.observePrimalPhase("PRIMAL_CONTINUATION", outcome, 0L)
        return outcome == "PENDING"
    }

    // Harvest the global cut pool and capture the root relaxation bound; search bounds only from level 1 down, so
    // this is the sole root capture.
    private fun initRootLp(token: ExecutionControl): Boolean {
        if (lpEngine.rootBoundHandoffTracked && rootBoundHandoffBaseline == null) {
            val domain = lpEngine.linearLowerBound(objective, session).takeUnless { it == Long.MIN_VALUE }?.toDouble()
            val shared = params.objectiveLowerBoundSupplier?.invoke()?.takeIf { it.isFinite() }
            rootBoundHandoffBaseline = listOfNotNull(domain, shared).maxOrNull() ?: Double.NaN
        }
        val relaxer = lpEngine.harvestRootRelaxation(token) ?: return false
        val rootBound = lpEngine.rootLpRelaxationBound(relaxer, lpEngine.lpGlobalCuts, token,
            preparationCancellation = rootLpPreparationBudget())
        captureRootHandoffFloor(rootBound)
        sink.lp.observeRootBound(0, rootBound)
        // A sound global lower bound a peer can pair with its own incumbent; NaN means no LP structure.
        if (!rootBound.isNaN()) params.objectiveLowerBoundSink?.invoke(rootBound)
        if (rootBound > provedRootBound) provedRootBound = rootBound
        return true
    }

    private fun captureRootHandoffFloor(rootBound: Double) {
        if (!lpEngine.rootBoundHandoffTracked || rootBoundHandoffFloorCaptured || !rootBound.isFinite()) return
        rootBoundHandoffBaseline = maxOf(rootBound, rootBoundHandoffBaseline?.takeIf { it.isFinite() } ?: rootBound)
        rootBoundHandoffFloorCaptured = true
    }

    private fun publishRootLpBound(rootBound: Double) {
        captureRootHandoffFloor(rootBound)
        if (!rootBound.isFinite() || rootBound <= provedRootBound) return
        sink.lp.observeRootBound(0, rootBound)
        params.objectiveLowerBoundSink?.invoke(rootBound)
        provedRootBound = rootBound
        LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.ROOT))
    }

    // Root LP budget: the run's cancellation OR-ed with rootBudgetFraction of the time remaining, capped at
    // rootBudgetMillis, so root work cannot consume a short solve. Only the absolute cap applies when no remaining
    // time is known. It also stops at rootMaxWork or the shared LP work allowance. A non-positive fraction
    // disables the cap.
    private fun rootLpBudget(): ExecutionControl {
        val fraction = params.lpPlan.rootBudgetFraction
        if (fraction <= 0.0) return params.cancellation
        val cap = params.lpPlan.rootBudgetMillis
        val remaining = remainingBudgetMillis()
        val budgetMillis = if (remaining != null) minOf((remaining * fraction).toLong(), cap) else cap
        // Work first, clock second: a time-bounded harvest keeps a different set of cuts on every run, while a
        // work bound makes it a property of the model. The deadline is the backstop for cost the meter cannot see.
        return rootLpPreparationBudget() or
            if (params.cancellation.workScheduled())
                ExecutionControl.Never else
                ExecutionControl.after(budgetMillis.coerceAtLeast(0).milliseconds)
    }

    private fun rootLpPreparationBudget(): ExecutionControl {
        if (params.lpPlan.rootBudgetFraction <= 0.0) return params.cancellation
        val opsBudget = lpEngine.params.lpPlan.rootMaxWork
        return params.cancellation or
            ExecutionControl {
                lpEngine.workSpentExceeds(opsBudget, sink.lp.standaloneWork) ||
                    lpEngine.lpWorkAllowanceSpent(sink.lp.standaloneWork)
            }
    }

    // The armed slice end on the pausable path, else solveBudgetMillis minus the time since startMark.
    private fun remainingBudgetMillis(): Long? {
        slice.deadline?.let { return (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds }
        return params.solveBudgetMillis?.let { it - startMark.elapsedNow().inWholeMilliseconds }
    }

    private fun drainLpNogoods(): Boolean {
        val lpNogoods = lpEngine.lpNogoods ?: return false
        for (entry in lpNogoods.drain()) {
            val nogood = entry.literals
            if (session.bindingInForce) {
                // Conditioned on the binding like any derivation under it: it retires with the binding and is never
                // published. A registered nogood entered the session that way when it was found.
                if (entry.registered) continue
                val scoped = session.bindingScopedClause(nogood) ?: continue
                if (scoped.isEmpty()) return true
                val res = session.addLearnedClause(Clause(scoped), lbd = scoped.size)
                if (res is PropagationResult.Unsat) return true
                continue
            }
            if (!entry.registered) {
                val res = session.addLearnedClause(Clause(nogood), lbd = nogood.size, permanent = true)
                if (res is PropagationResult.Unsat) return true
            }
            // Complete source premises make these feasibility clauses independent of the incumbent.
            if (!session.withholdsExports) {
                params.clauseExchange?.publishGlobal(session.asSharedClause(nogood, nogood.size))
            }
        }
        return false
    }

    // LP guidance affects only branch order; the shared runner still owns every frame and retraction.
    private inner class LpGuidedBranching : BacktrackBranching {
        override fun onBranch(variable: VarRef) {
            lpHints?.branch(variable)
        }

        override fun onCommit(decision: SearchDecision, depth: Int) {
            lpHints?.commit(decision, depth, params.cancellation)
        }

        override fun onRestart() {
            lpHints?.resetHistory()
            restartRootTargetsPending = incumbents.current() == null &&
                lpEngine.rootPrimalTargets?.components?.offered == true
            lpEngine.restartRootPrimalTargets()
        }

        override fun pick(session: PropagationSession): VarRef? {
            if (incumbents.current() == null) {
                lpEngine.pickRootComponent(session, params.cancellation)?.let {
                    lpHints?.selected(null)
                    return it
                }
            }
            return lpEngine.lpBranchPick(session, lpHints)
        }

        override fun refineVariable(session: PropagationSession, baseline: VarRef): VarRef =
            lpHints?.pickCheckedHistory(lpEngine, session, baseline) ?: baseline

        override fun orderValues(variable: VarRef, values: Sequence<Long>): Sequence<Long> {
            val rooted = lpEngine.orderRootValues(variable, values)
            return lpHints?.order(variable, rooted) ?: rooted
        }

        override fun orderAlternatives(variable: VarRef, alternatives: List<SearchDecision>): List<SearchDecision> {
            val passive = lpHints?.orderAlternatives(variable, alternatives, params.cancellation) ?: alternatives
            return lpHints?.orderCheckedHistory(lpEngine, variable, passive) ?: passive
        }
    }

    private inner class LpNodePolicy : SearchNodePolicy {
        override fun beforeBranch(context: SearchContext): SearchNodeDisposition {
            slice.charge()
            if (pausable && slice.workExpired()) return SearchNodeDisposition.Pause
            when (simplify(context, false)) {
                SearchRunDisposition.Exhausted -> return SearchNodeDisposition.Prune
                SearchRunDisposition.Pause -> return SearchNodeDisposition.Pause
                SearchRunDisposition.Indeterminate -> return SearchNodeDisposition.Indeterminate
                SearchRunDisposition.Continue -> Unit
            }
            if (context.decisionLevel == run.rootLevel) {
                when (followCutoffRowAtRoot()) {
                    // A root with no frame left to try, so the prune exhausts the search.
                    SearchRunDisposition.Exhausted -> return SearchNodeDisposition.Prune
                    SearchRunDisposition.Pause -> return SearchNodeDisposition.Pause
                    SearchRunDisposition.Indeterminate -> return SearchNodeDisposition.Indeterminate
                    SearchRunDisposition.Continue -> Unit
                }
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
                    lpEngine.linearBoundDominates(session, exactBound)
                else
                    lpEngine.linearBoundDominates(session, effectiveBound)
                if (dominated) return SearchNodeDisposition.Prune
            }
            // Persistent LP fixings may use only a cutoff that survives every later repair. Elsewhere a node whose
            // bound lies within the optimality gap of the incumbent holds no point the search must still find.
            val lpBound = if (rebindable) externalBound
            else params.optimalityGap?.cutoff(effectiveBound) ?: effectiveBound
            val gapCutoff = lpBound < effectiveBound
            lpEngine.fixingCutoff = if (gapCutoff) effectiveBound else Double.NaN
            lpHints?.beginNode(context.decisionLevel, lpBound)
            if (restartRootTargetsPending && context.decisionLevel == 0 && incumbents.current() == null) {
                restartRootTargetsPending = false
                lpEngine.refreshRootPrimalTargets(session, params.cancellation)
            }
            val noIncumbent = incumbents.current() == null
            val deferSimplex = noIncumbent &&
                lpEngine.prepareRootComponentOrder(session, params.cancellation) != null
            if (deferSimplex) {
                sink.lp.observePrimalPhase("PRIMAL_COMPONENT_ORDER", "NODE_QUERY_DEFERRED", 0L)
            }
            val pruned = lpEngine.pruneNode(session, lpBound, singleObj?.varId ?: -1,
                singleObj?.ascending ?: true, deferSimplex = deferSimplex)
            lpEngine.fixingCutoff = Double.NaN
            lpHints?.finishNode(lpEngine.cpAdapter.currentModel?.exactState)
            // Fixings read the incumbent's own cutoff, so only a prune whose bound stays below that cutoff relies on
            // the gap; it and everything learned from it hold only for points below the recorded bound.
            val gap = params.optimalityGap
            if (gapCutoff && pruned && gap != null) {
                val proved = gap.proved(lpEngine.lastPruneBound)
                if (proved < effectiveBound) {
                    appliedOptimalityGap = true
                    if (proved < gapFloor) gapFloor = proved
                }
            }
            if (!pruned) {
                return SearchNodeDisposition.Expand
            }
            val learned = cp.mappedLearnedConstraint(lpEngine.lastBackjump())
            return if (learned != null &&
                learned.asserting &&
                !session.learnedConstraintSatisfied(learned)
            ) {
                sink.lp.observeBackjump()
                SearchNodeDisposition.Backjump(LpLearnedConflict(learned, cp))
            } else {
                SearchNodeDisposition.Prune
            }
        }
    }

    private inner class IncumbentPolicy : SearchModelPolicy {
        override fun onModel(
            model: com.eignex.klause.solver.search.AssembledSearchModel,
            context: SearchContext,
        ): SearchModelDisposition {
            val sample = model.valueOf(completedSearchSample) ?: checkNotNull(model.valueOf(cp.assignmentKey))
            var unresolved = false
            var incomplete = false
            var resourceStopped = false
            val incumbent = if (problem.numRealVars == 0) {
                recordIfImproving(sample, objective.evaluate(sample))
            } else {
                val real = searchedLeaf(sample, if (pausable) {
                    advanceRealLeaf(sample) ?: return SearchModelDisposition.Pause
                } else completeLeaf(sample, runEndToken())) ?: return SearchModelDisposition.Pause
                resourceStopped = real === stoppedOptimizationLeaf
                real.unattainedInfimum?.let { return infimumLeaf(sample, real, it) }
                when (real.verdict) {
                    LpVerdict.INFEASIBLE -> null

                    LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND -> {
                        val witness = real.uncertifiedReals?.let {
                            sample.copy(reals = it, exactReals = real.uncertifiedExactReals)
                        }
                        val accepted = witness != null && !params.cancellation() &&
                            params.toleranceCheck?.invoke(witness) == true && !params.cancellation()
                        if (pausable && params.cancellation()) return SearchModelDisposition.Pause
                        val published = if (accepted)
                            recordIfImproving(checkNotNull(witness),
                                objective.evaluate(witness)) else
                            null
                        incomplete = published != null
                        unresolved = published == null
                        published
                    }

                    // A checked ray ends the run whatever the incumbent: no objective value bounds the model.
                    LpVerdict.UNBOUNDED -> {
                        unboundedLeaf = sample.copy(reals = real.reals, exactReals = real.exactReals) to
                            checkNotNull(real.direction)
                        null
                    }

                    LpVerdict.FEASIBLE,
                    LpVerdict.ATTAINED_OPTIMUM,
                    LpVerdict.TOLERANCE_OPTIMUM,
                    -> {
                        // A tolerance optimum completes the leaf on purpose: the source's own semantics accept it.
                        if (real.verdict !in setOf(LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM)) {
                            incomplete = true
                        }
                        val full = sample.copy(reals = real.reals, exactReals = real.exactReals)
                        recordIfImproving(full, objective.evaluate(full))
                    }
                }
            }
            pendingRealResult = null
            stoppedOptimizationLeaf = null
            clearOptimization()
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
        private fun infimumLeaf(sample: Sample, real: LeafRealResult, infimum: BigFraction): SearchModelDisposition {
            val discrete = sample.copy(reals = DoubleArray(problem.numRealVars),
                exactReals = List(problem.numRealVars) { BigFraction.ZERO })
            val floor = objective.evaluateExact(discrete) + infimum
            unattainedFloor = unattainedFloor?.let { if (floor < it) floor else it } ?: floor
            val point = real.exactReals?.let { sample.copy(reals = real.reals, exactReals = it) }
                ?: real.uncertifiedReals?.let { sample.copy(reals = it, exactReals = real.uncertifiedExactReals) }
                    ?.takeIf { params.toleranceCheck?.invoke(it) == true }
            if (pausable && params.cancellation()) return SearchModelDisposition.Pause
            pendingRealResult = null
            clearOptimization()
            pendingIncumbent = point?.let { recordIfImproving(it, objective.evaluate(it)) }
            return SearchModelDisposition.Skip
        }
    }

    private inner class OptimizationTraversalPolicy :
        SearchTraversalPolicy,
        SearchRunLifecycle {
        val restartImports = RestartClauseImports(cp)

        override val solveParams: SearchSolveParams
            get() = SearchSolveParams(
                maxDecisions = params.nodeBudget?.allowance?.decisionsLeft() ?: Long.MAX_VALUE, restart = restart,
            )
        override val booleanBranching = BooleanBranching.None

        // A decision charges both decisionLimit, which bounds one slice and is refilled whenever a driver re-enters,
        // and the solve-spanning nodeBudget.
        override val decisionBudget = SearchDecisionBudget {
            val withinSlice = --decisionLimit >= 0L
            val budget = params.nodeBudget?.allowance ?: return@SearchDecisionBudget withinSlice
            budget.spend()
            withinSlice && !budget.exhausted()
        }
        override val observer = brancher
        override val modelContinuation = if (rebindable) {
            SearchModelContinuation.Chronological
        } else {
            SearchModelContinuation.BlockAtRoot
        }
        override val modelPolicy: SearchModelPolicy = IncumbentPolicy()
        override val pauseBeforeDecision: () -> Boolean = {
            slice.charge()
            pausable && (slice.workExpired() || slicePauseReached())
        }
        override val nodePolicy: SearchNodePolicy = LpNodePolicy()
        override val lifecycle: SearchRunLifecycle get() = this

        // Replaying a peer point bypasses the LP tree's alternative ordering.
        private val replayPooledIncumbent: Boolean get() = !lpEngine.params.lpPlan.lbTreeSearch

        override fun onResume(context: SearchContext): SearchRunDisposition {
            if (restartImports.pending) return finishRestart(context)
            val simplified = simplify(context, false)
            if (simplified != SearchRunDisposition.Continue) return simplified
            if (leafPending) return SearchRunDisposition.Continue
            boundExchange.applySharedFloor()
            val local = incumbents.current()
            if (params.valueSelector is SolutionGuided && (local != null || lpEngine.params.lpPlan.bounding)) {
                pooledIncumbents?.poll()?.takeIf { local == null || it.objective < local.objective.display }?.let {
                    val replay = local == null && replayPooledIncumbent
                    brancher.importPooledSolution(it.assignment, guideValues = true, replay = replay)
                    params.branchObserver.observeGuidance(PooledGuidanceKind.IMPORT) {
                        PooledGuidanceObservation(PooledGuidanceKind.IMPORT, replay, "resume",
                            it.version, it.objective, local?.objective?.display,
                            local?.objective?.exact?.guidanceText(),
                            observedExternalCutoff, rootRoundingPending || rootLayoutPending)
                    }
                }
            }
            return SearchRunDisposition.Continue
        }

        override fun onModelBlocked(context: SearchContext): SearchRunDisposition = applyObjectiveBound()

        override fun onRestart(context: SearchContext): SearchRunDisposition {
            if (drainLpNogoods()) return SearchRunDisposition.Exhausted
            params.clauseExchange?.let { restartImports.exchange(it, context) }
            return finishRestart(context)
        }

        private fun finishRestart(context: SearchContext): SearchRunDisposition {
            val imports = restartImports.advance(context)
            if (imports == SearchRunDisposition.Pause && !pausable) return SearchRunDisposition.Indeterminate
            if (imports != SearchRunDisposition.Continue) return imports
            params.cutExchange?.let { lpEngine.exchangeCuts(it) }
            val bound = applyObjectiveBound()
            if (bound != SearchRunDisposition.Continue) return bound
            boundExchange.applySharedFloor()
            boundExchange.publishFloor()
            boundExchange.importGlobalVarBounds()
            forgetIfOverCap(session, params, inprocessing?.retainsPublication == true)
            val simplified = simplify(context, true)
            if (simplified != SearchRunDisposition.Continue) return simplified
            // A restart is a root, so a pooled point replays from a consistent prefix when no local incumbent exists.
            pooledIncumbents?.poll()?.let {
                val replay = replayPooledIncumbent && incumbents.current() == null
                brancher.importPooledSolution(it.assignment, replay = replay)
            }
            return SearchRunDisposition.Continue
        }

        override fun onCancellation(context: SearchContext): SearchRunDisposition {
            clauseExchangeEnded = true
            params.clauseExchange?.onSearchEnd(session)
            return if (pausable) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
        }
    }

    private fun simplify(context: SearchContext, restart: Boolean): SearchRunDisposition {
        session.retainedInprocessingMemory = inprocessing?.let { it::retainedMemory }
        learnedMemory.run(session, params, inprocessing, sink.search, this@ResumableMinimize.restart.conflicts)
        if (context.decisionLevel != 0) return SearchRunDisposition.Continue
        val refresh = if (restart) inprocessing?.onRestart(session, params) else inprocessing?.onRoot(session, params)
        if (session.isUnsatAtRoot) return SearchRunDisposition.Exhausted
        if (refresh != true) return SearchRunDisposition.Continue
        val result = checkNotNull(inprocessing).refreshRoot(cp, context, params)
        if (result == null) return if (pausable) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
        if (result is ComponentResult.Conflict) return SearchRunDisposition.Exhausted
        if (result == ComponentResult.Indeterminate) {
            return if (pausable) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
        }
        return SearchRunDisposition.Continue
    }

    @Suppress("ReturnCount")
    private fun excludeModelByObjectiveBound(
        model: AssembledSearchModel,
    ): SearchRunDisposition? {
        if (rebindable || problem.numRealVars != 0) return null
        val selected = singleObj ?: return null
        val sample = model.valueOf(completedSearchSample) ?: model.valueOf(cp.assignmentKey) ?: return null
        val best = objVarBest ?: return null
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
