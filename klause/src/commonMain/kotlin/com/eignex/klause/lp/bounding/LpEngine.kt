package com.eignex.klause.lp.bounding

import com.eignex.klause.bound.CumulativeEnergeticBound
import com.eignex.klause.bound.CumulativeFlowBound
import com.eignex.klause.bound.LagrangianBound
import com.eignex.klause.bound.LagrangianDualBound
import com.eignex.klause.bound.SchedulingFeasibilityBound
import com.eignex.klause.bound.StripEnergyFloor
import com.eignex.klause.bound.StripEnergyMakespanBound
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.cut.AggregationMirSeparator
import com.eignex.klause.lp.cut.AllDifferentSeparator
import com.eignex.klause.lp.cut.AssignmentObjectiveCut
import com.eignex.klause.lp.cut.CircuitSeparator
import com.eignex.klause.lp.cut.CliqueCutSeparator
import com.eignex.klause.lp.cut.CutExchange
import com.eignex.klause.lp.cut.CutPool
import com.eignex.klause.lp.cut.CutSeparator
import com.eignex.klause.lp.cut.CutSharing
import com.eignex.klause.lp.cut.FlowCoverSeparator
import com.eignex.klause.lp.cut.GccSeparator
import com.eignex.klause.lp.cut.ImpliedBoundSeparator
import com.eignex.klause.lp.cut.KnapsackCoverSeparator
import com.eignex.klause.lp.cut.SchedulingCompletionSeparator
import com.eignex.klause.lp.cut.SharedCut
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpCounterResults
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpNumericalDirectionalBounds
import com.eignex.klause.lp.engine.LpPhaseMetrics
import com.eignex.klause.lp.engine.LpPhaseTimer
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpPrimalGuidance
import com.eignex.klause.lp.engine.LpProbeDirections
import com.eignex.klause.lp.engine.LpProbeMetrics
import com.eignex.klause.lp.engine.LpScopedRows
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveCursor
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.LpSolveSession
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.newPersistentLpSolver
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LeafRealResult
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpAuxiliarySources
import com.eignex.klause.lp.relaxation.LpExplanation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.lp.relaxation.exactLeafResult
import com.eignex.klause.lp.relaxation.floatReals
import com.eignex.klause.lp.relaxation.gatedEnforcement
import com.eignex.klause.lp.relaxation.observeConsumption
import com.eignex.klause.lp.relaxation.openLeafInteriorPoint
import com.eignex.klause.lp.relaxation.openLeafToleranceSolve
import com.eignex.klause.lp.relaxation.prepareSchedulingViews
import com.eignex.klause.lp.relaxation.toleranceUnboundedLeaf
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.ConflictAnalyzer.AnalysisResult.Learned
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.floatingOptimumAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.util.CONSTRUCTION_BATCH_SIZE
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.constructionLongArray
import com.eignex.klause.util.linearRowActivity
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.saturatedAdd
import kotlin.coroutines.cancellation.CancellationException
import kotlin.math.abs
import kotlin.time.TimeSource

private const val ROOT_PRIMAL_GUIDANCE_BYTES = 1024L * 1024L
private const val ROOT_PRIMAL_TARGET_HEADER_BYTES = 64L
private const val ROOT_PROGRESS_CHECK_WORK = 16L
private val ROOT_PROGRESS_PHASES = setOf("ProgressPhaseDUAL", "ProgressPhaseBOXED_DUAL",
    "ProgressPhasePRIMAL_FEASIBILITY", "ProgressPhasePRIMAL_OBJECTIVE")

private class RootProgress(
    val continuation: Long,
    val attempt: Long,
    val work: Long,
    val samples: Long,
    val violated: Long,
    val phase: String,
    val defer: Boolean,
)

// Magnitude below which every Long and the cutoff it is compared to are exact doubles.
private const val EXACT_LONG_DOUBLE = 9_007_199_254_740_992.0

// One simplex re-solves the node-invariant relaxation with its kept factorization. The model is a pure
// function of the enforcement, so lastEnforced/lastFeasible memoize the previous feasible verdict.
internal class GatedResidual(
    val relaxation: LpRelaxation,
    val simplex: PersistentLpSolver,
    val enforced: BooleanArray,
) {
    val lastEnforced: BooleanArray = BooleanArray(enforced.size)
    var lastFeasible: Boolean = false
}

internal class RootRoundingWarmStart(
    val objective: LinearObjective,
    val relaxation: LpRelaxation,
    val basis: Basis? = null,
    val primal: DoubleArray? = null,
    val knownColumns: BooleanArray? = null,
    val sourceProblem: Problem? = null,
    val auxiliaryPoint: Boolean = false,
) {
    var pinning: PropagationSession? = null
    var stage: RootRoundingStage = RootRoundingStage.NEAREST
    var seedSample: Sample? = null
    var roundingComplete: Boolean = false
    var componentRounding: RootComponentRounding? = null
}

internal class MutableExecutionControl(
    var delegate: ExecutionControl = ExecutionControl.Never,
) : ExecutionControl() {
    override fun isCancelled(): Boolean = delegate()
    override fun deadline() = delegate.deadline()
    override val accounting get() = delegate.accounting
    override val admission get() = admissionFrom(delegate)
    override val workScheduled: Boolean get() = delegate.workScheduled
    override val stopPolling get() = delegate.stopPolling
}

internal class PendingRootSolve(
    val relaxation: LpRelaxation,
    val sourceProblem: Problem?,
    val solver: ResumableLpSolver,
    val cursor: LpSolveCursor<FloatLpResult?>,
    var reported: LpSolveMetrics,
    private val invocation: MutableExecutionControl,
    val continuation: Long,
) : AutoCloseable {
    var attempts: Long = 0L
        private set

    val pausedTrialAttempt: Long?
        get() = attempts.takeIf { it > 0L && it < Long.MAX_VALUE }

    val pausedTrialContinuation: Long?
        get() = pausedTrialAttempt?.let { continuation }

    fun advance(quantum: Long, cancellation: ExecutionControl): LpSolveStep<FloatLpResult?> {
        if (attempts < Long.MAX_VALUE) attempts++
        invocation.delegate = cancellation
        return try {
            cursor.advance(quantum) { cancellation() }
        } finally {
            invocation.delegate = ExecutionControl.Never
        }
    }

    @Suppress("TooGenericExceptionCaught") // Cleanup must preserve primary cursor failure while closing the solver.
    override fun close() {
        var failure: Throwable? = null
        try {
            cursor.close()
        } catch (primary: Throwable) {
            failure = primary
        }
        try {
            solver.close()
        } catch (closeFailure: Throwable) {
            if (failure != null) failure.addSuppressed(closeFailure) else failure = closeFailure
        }
        if (failure != null) throw failure
    }
}

internal enum class LpRounding { NEAREST, UP, DOWN }

internal enum class RootRoundingStage { NEAREST, SEED, UP, DOWN }

internal enum class LpRootQueryPolicy {
    SHARED_WORK,
    SEPARATE_PREPARATION,
    INTERRUPTED_WORK,
    CHECKPOINTED_WORK,
}

// Per-node relaxation-bounding runtime for branch-and-bound: owns the relaxer, cut separators and pool,
// the combinatorial bounds, the effort ladder, warm-start bases, branching hints and the LP nogood pool.
// Fields stay null or empty when their feature is off, so the prune cascade skips those arms.
internal class LpEngine(
    val problem: Problem,
    internal val objective: LinearObjective,
    params0: LpParams,
    internal val sink: SolveStatsSink,
    internal val solveContext: LpSolveContext = LpSolveContext.Production,
    private val deferred: Boolean = false,
    internal val projections: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
    private val nodeWorkAllowance: () -> Long? = { null },
    private val rootWorkAllowance: () -> Long? = nodeWorkAllowance,
    private val containingWork: (Long) -> Unit = {},
    private val rootQueryPolicy: LpRootQueryPolicy = LpRootQueryPolicy.SHARED_WORK,
    internal val sourcePreparation: LpSourcePreparation =
        params0.lpConfig?.sourcePreparation ?: params0.lpPlan.sourcePreparation,
    private val eagerSourcePreparation: Boolean = false,
    rootPointObserver: LpRootPointObserver? = null,
    private val scopedSearch: Boolean = false,
) : AutoCloseable {
    init {
        projections?.requireSource(problem)
        require(rootQueryPolicy == LpRootQueryPolicy.SHARED_WORK || (params0.lpPlan.boundMaxDepth == 0 &&
            lpWorkAllowance(params0.solveBudgetMillis, params0.lpPlan.lpWorkBudgetFraction) > 0L))
    }

    private var rootPointObserver = rootPointObserver
    internal val numericalCutTrial = params0.lpConfig
        ?.takeIf { it.resolved(LpTechnique.BOUNDING) && it.overrides[LpTechnique.CUTS] != false }
        ?.numericalMpsCutSource
        ?.takeIf { solveContext.numericalDeductions }
        ?.let(::NumericalCutTrial)
        ?.also {
            sink.lp.cutLifecycle.event(CutFamily.SOURCE_AGGREGATION, "FLOAT_RECEIVER", "BOUND_TO_WORKER")
        }
    private val rootPointOwner = rootPointObserver?.let { Any() }
    private var rootPointSequence = 0L
    private var rootPointQuery = 0L
    private var rootPointRetiring = false
    private var closed = false
    private val requestedPlan = params0.lpPlan
    internal var sparseTrialActive = false
        private set
    private var rootBoundHandedOff = false
    private var rootProgress: RootProgress? = null
    private var automaticOrdinaryNodes = false
    private var sparseRootWork = false
    private var admittedSourceLayout: LpRelaxation? = null
    private val sparseTrialRequested = params0.lpConfig?.overrides?.get(LpTechnique.SPARSE_TRIAL) == true
    internal var primalPropagationWork: Long = 0L
    internal var primalSearchWork: Long = 0L
    internal var rootPrimalTargets: RootPrimalTargets? = null
        private set(value) {
            val previous = field
            field = value
            if (rootPointObservationEnabled && previous !== value) {
                observeRootPoint(LpRootPointStage.TARGETS,
                    if (value == null) LpRootPointDisposition.CLEARED else LpRootPointDisposition.RETAINED,
                    point = value?.coordinates, previousPoint = previous?.coordinates,
                    auxiliary = value?.auxiliary == true, partial = value?.knownColumns != null)
            }
        }
    private var restartRootTargets: RootPrimalTargets? = null
    internal var rootComponentValues: RootComponentValues? = null
        private set
    internal var rootRoundingWarmStart: RootRoundingWarmStart? = null
        set(value) {
            val previous = field
            if (field !== value) {
                if (value == null || value.primal != null || pendingRootSolve?.relaxation !== value.relaxation) {
                    closePendingRootSolve()
                }
                rootProgress = null
                field?.pinning?.releaseRetainedState()
                if (value != null) {
                    clearRootPrimalTargets(retainComponentValues = true, retainRestartTargets = true)
                }
            }
            field = value
            if (rootPointObservationEnabled && previous !== value) {
                observeRootPoint(LpRootPointStage.GUIDANCE,
                    if (value == null) LpRootPointDisposition.CLEARED else LpRootPointDisposition.REPLACED,
                    model = value?.relaxation?.model, point = value?.primal, previousPoint = previous?.primal,
                    auxiliary = value?.auxiliaryPoint == true, partial = value?.knownColumns != null,
                    pointObjective = value?.objective)
            }
        }
    internal var rootRoundingInterrupted: Boolean = false
    internal var pendingRootSolve: PendingRootSolve? = null
        private set
    private var nextRootContinuation = 0L

    internal fun nextPendingRootContinuation(): Long {
        if (nextRootContinuation < Long.MAX_VALUE) nextRootContinuation++
        return nextRootContinuation
    }

    internal val ordinaryRootHandoffActive: Boolean
        get() = !sparseTrialActive && !params.lpPlan.componentOwnership && params.lpPlan.probe &&
            pendingRootSolve != null

    internal val rootBoundHandoffTracked: Boolean
        get() = automaticSparseTrial ||
            (!sparseTrialActive && !params.lpPlan.componentOwnership && params.lpPlan.probe)

    internal fun retainPendingRootSolve(pending: PendingRootSolve) {
        if (pendingRootSolve !== pending) closePendingRootSolve()
        pendingRootSolve = pending
    }

    internal fun takePendingRootSolve(): PendingRootSolve? = pendingRootSolve.also { pendingRootSolve = null }

    internal fun closePendingRootSolve() {
        val pending = pendingRootSolve ?: return
        pendingRootSolve = null
        pending.close()
    }

    internal fun handoffRootBoundSearch() {
        rootBoundHandedOff = true
        rootRoundingInterrupted = false
        closePendingRootSolve()
        rootRoundingWarmStart = null
        propagator.releaseSolver()
    }

    internal fun resetRootBoundSearch() {
        rootProgress = null
        rootBoundHandedOff = false
        sparseRootWork = sparseTrialActive
        continuedRootLowerBound = null
        measuredRootLowerBound = null
        closePendingRootSolve()
    }

    internal val rootRoundingQueryPaused: Boolean
        get() {
            val guidance = rootRoundingWarmStart ?: return false
            if (guidance.primal != null) return false
            return (ownsRootPrimalModel(guidance.relaxation.model) && propagator.floatPaused) ||
                pendingRootSolve?.relaxation === guidance.relaxation
        }

    internal fun deferAutomaticRootHandoff(afterQuery: Boolean): Boolean {
        val guidance = rootRoundingWarmStart
        val pending = pendingRootSolve
        val usesOrdinary = ordinaryRootHandoffActive && pending != null && guidance != null &&
            pending.relaxation === guidance.relaxation
        val usesAutomatic = automaticSparseTrial
        if ((!usesAutomatic && !usesOrdinary) || guidance == null || guidance.objective !== objective ||
            guidance.sourceProblem !== problem || !rootRoundingQueryPaused ||
            lpWorkAllowanceSpent(ROOT_PROGRESS_CHECK_WORK)
        ) {
            rootProgress = null
            return false
        }
        val remainingBefore = if (usesOrdinary) {
            rootPrimalRemainingWork() ?: Long.MAX_VALUE
        } else {
            retainedRootCumulativeWork()
        }
        if (remainingBefore <= ROOT_PROGRESS_CHECK_WORK) {
            rootProgress = null
            return false
        }
        noteNodeOverhead(ROOT_PROGRESS_CHECK_WORK)
        val continuation = if (usesOrdinary) pending.pausedTrialContinuation else propagator.pausedTrialContinuation
        val attempt = if (usesOrdinary) pending.pausedTrialAttempt else propagator.pausedTrialAttempt
        val progress = if (usesOrdinary) pending.solver.trialProgress else propagator.pausedTrialProgress
        val work = progress["NumericalWork"]
        val samples = progress["ProgressSamples"]
        val violated = progress["LastViolatedBasics"]
        val phase = progress.entries.singleOrNull { it.key.startsWith("ProgressPhase") }
            ?.takeIf { it.value == 1L && it.key in ROOT_PROGRESS_PHASES }?.key
        if (continuation == null || attempt == null || work == null || work < 0L ||
            samples == null || samples !in 1L..255L || violated == null ||
            violated !in 0L..guidance.relaxation.model.m.toLong() || phase == null
        ) {
            rootProgress = null
            return false
        }
        val previous = rootProgress
        // A permission bridges a pre-query check; another attempt must earn its own fresh sample.
        val defer = if (previous == null || previous.continuation != continuation || previous.phase != phase) {
            false
        } else if (previous.attempt == attempt && previous.work == work &&
            previous.samples == samples && previous.violated == violated
        ) {
            !afterQuery && previous.defer
        } else {
            previous.attempt < attempt && work > previous.work && samples > previous.samples &&
                violated < previous.violated
        }
        rootProgress = RootProgress(continuation, attempt, work, samples, violated, phase, defer)
        val remainingAfter = if (usesOrdinary) {
            rootPrimalRemainingWork() ?: Long.MAX_VALUE
        } else {
            retainedRootCumulativeWork()
        }
        return defer && remainingAfter > 0L
    }
    private val selectedSourceRelaxation: CpToLpRelaxation? by lazy {
        if (projections?.builtInRelaxation == false) {
            CpToLpRelaxation(problem, objective, realResidual = true, projections = null)
        } else null
    }

    // Retain the model and discrete warm-start caches; only native factor-owning solvers are released.
    @Suppress("TooGenericExceptionCaught") // cleanup must preserve arbitrary failures from owned solvers
    internal fun releasePersistentSolvers() {
        rootProgress = null
        var failure: Throwable? = null
        val node = nodeSimplex
        nodeSimplex = null
        val gated = gatedFilter?.simplex
        gatedFilter = null
        gatedResolved = false
        val rootSolve = pendingRootSolve
        pendingRootSolve = null
        for (solver in listOfNotNull(node, gated, rootSolve)) {
            try {
                solver.close()
            } catch (closeFailure: Throwable) {
                failure?.addSuppressed(closeFailure) ?: run { failure = closeFailure }
            }
        }
        try {
            leafSolver?.releaseSolvers()
        } catch (closeFailure: Throwable) {
            failure?.addSuppressed(closeFailure) ?: run { failure = closeFailure }
        }
        try {
            propagator.releaseSolver()
        } catch (closeFailure: Throwable) {
            failure?.addSuppressed(closeFailure) ?: run { failure = closeFailure }
        }
        failure?.let { throw it }
    }

    override fun close() {
        if (closed) return
        closed = true
        numericalCutTrial?.recordClosestOpen(this)
        try {
            if (rootPointObservationEnabled) {
                observeRootPoint(LpRootPointStage.CLOSE_BEGIN, LpRootPointDisposition.BEGIN,
                    point = rootRoundingWarmStart?.primal, previousPoint = rootPrimalTargets?.coordinates)
            }
        } finally {
            rootPointRetiring = true
            try {
                releaseOnClose()
            } finally {
                rootPointRetiring = false
            }
        }
        if (rootPointObservationEnabled) {
            observeRootPoint(LpRootPointStage.CLOSE_END, LpRootPointDisposition.END)
        }
    }

    private fun releaseOnClose() {
        discardRootLayoutPreparation()
        preparedRootRelaxation = null
        persistentRelaxation = null
        persistentRelaxer = null
        sourceRootBoundLayout = null
        rootRoundingWarmStart = null
        clearRootPrimalTargets()
        rootRoundingInterrupted = false
        val observed = sink.lp.cutLifecycle
        val previousFamilies = observed.families
        val previousRecipe = observed.recipe
        val previousKind = observed.kind
        beginCutAttribution(LpRoute.NODE)
        observed.families = cutPool.cuts().mapTo(HashSet()) { it.family }
        try {
            observed.measureShared("RETIREMENT") {
                try {
                    releasePersistentSolvers()
                } finally {
                    propagator.close()
                }
            }
        } finally {
            observed.families = previousFamilies
            observed.recipe = previousRecipe
            observed.kind = previousKind
        }
    }

    internal fun forObjective(
        next: LinearObjective,
        token: ExecutionControl,
        rootProbe: Boolean = false,
    ): LpEngine {
        requireOpen()
        return LpEngine(
            problem,
            next,
            LpParams(
                requestedPlan,
                params.lpConfig,
                token,
                params.solveBudgetMillis,
                params.randomSeed,
                params.zeroObjectivePricing,
            ).withComponentReuseWorkHorizon(params.componentReuseWorkHorizon),
            sink,
            solveContext,
            projections = projections,
            nodeWorkAllowance = if (rootProbe) {
                {
                    rootPrimalWorkBudget(sink.lp.standaloneWork).takeIf { it > 0L }?.let { root ->
                        nodeQueryWorkBudget()?.let { minOf(root, it) } ?: root
                    } ?: nodeQueryWorkBudget()
                }
            } else nodeWorkAllowance,
            rootWorkAllowance = if (rootProbe) {
                {
                    rootPrimalWorkBudget(sink.lp.standaloneWork).takeIf { it > 0L }?.let { root ->
                        rootWorkAllowance()?.let { minOf(root, it.coerceAtLeast(0L)) } ?: root
                    } ?: rootWorkAllowance()
                }
            } else rootWorkAllowance,
            containingWork = { work -> if (rootProbe) chargeWork(work) },
            sourcePreparation = sourcePreparation,
            eagerSourcePreparation = eagerSourcePreparation,
            rootPointObserver = rootPointObserver,
        ).also { it.structuralCutSupport = structuralCutSupport }
    }

    internal val rootPointObservationEnabled: Boolean get() = rootPointObserver != null && !rootPointRetiring

    internal fun beginRootPointQuery(model: LpModel) {
        if (rootPointObserver == null) return
        if (rootPointQuery == Long.MAX_VALUE) {
            disableRootPointObservation()
            return
        }
        rootPointQuery++
        if (rootPointObservationEnabled) {
            observeRootPoint(LpRootPointStage.QUERY_CALL, LpRootPointDisposition.ENTERED, model)
        }
    }

    internal fun endRootPointQuery(model: LpModel, result: FloatLpResult?, paused: Boolean? = null,
        termination: LpFloatTermination? = null) {
        if (!rootPointObservationEnabled) return
        observeRootPoint(LpRootPointStage.QUERY_CALL, when {
            result?.optimal == true -> LpRootPointDisposition.OPTIMAL
            result != null -> LpRootPointDisposition.NON_OPTIMAL
            else -> LpRootPointDisposition.NO_RESULT
        }, model, result?.primal, paused = paused, termination = termination)
    }

    @Suppress("TooGenericExceptionCaught") // Observer failures must not interrupt the solve.
    internal fun observeRootPoint(
        stage: LpRootPointStage,
        disposition: LpRootPointDisposition,
        model: Any? = null,
        point: Any? = null,
        previousPoint: Any? = null,
        auxiliary: Boolean = false,
        partial: Boolean = false,
        sourceRoot: Boolean? = null,
        paused: Boolean? = null,
        termination: LpFloatTermination? = null,
        pointObjective: Any? = null,
        admission: LpRootAdmissionObservation? = null,
        valueCommit: LpRootValueCommit? = null,
        bound: Double? = null,
        priorSharedBound: Double? = null,
    ) {
        if (rootPointRetiring) return
        val observer = rootPointObserver ?: return
        if (rootPointSequence == Long.MAX_VALUE) {
            disableRootPointObservation()
            return
        }
        val event = LpRootPointObservation(checkNotNull(rootPointOwner), problem, objective,
            ++rootPointSequence, rootPointQuery, stage, disposition, model, point, previousPoint,
            automaticSparseTrial, auxiliary, partial, sourceRoot, paused, termination, pointObjective, admission,
            valueCommit, bound, priorSharedBound)
        try {
            observer.onRootPoint(event)
        } catch (failure: CancellationException) {
            throw failure
        } catch (_: Exception) {
            disableRootPointObservation()
        }
    }

    private fun disableRootPointObservation() {
        rootPointObserver = null
        sink.lp.observePrimalPhase("ROOT_POINT_OBSERVATION", "FAILED", 0L)
    }

    internal fun requireOpen() {
        check(!closed) { "LP engine is closed" }
    }

    // Returns the work charged.
    internal fun observeRootSolve(
        solver: LpSolver,
        metrics: com.eignex.klause.lp.engine.LpSolveMetrics = solver.lastMetrics,
    ): Long {
        val charged = observeRootWork(metrics)
        observeSparseTrial(solver)
        return charged
    }

    internal fun observeRootWork(
        metrics: com.eignex.klause.lp.engine.LpSolveMetrics,
        finished: Boolean = true,
    ): Long {
        val charged = if (retainedRootEnabled) metrics.copy(workOps =
            saturatedAdd(metrics.workOps, metrics.preparationOps)) else metrics
        sink.lp.observeEngineCost(LpRoute.ROOT, charged, finished)
        chargeWork(charged.workOps)
        return charged.workOps
    }

    internal fun retainRootPrimalGuidance(
        relaxation: LpRelaxation,
        result: FloatLpResult?,
        cancellation: ExecutionControl,
    ) {
        val declined = when {
            !params.lpPlan.probe -> LpRootPointDisposition.PROBE_DISABLED
            result?.optimal != true -> LpRootPointDisposition.NO_POINT
            cancellation() -> LpRootPointDisposition.CANCELLED
            else -> null
        }
        if (declined != null) {
            if (rootPointObservationEnabled) {
                observeRootPoint(LpRootPointStage.COPY, declined, relaxation.model, result?.primal)
            }
            return
        }
        val completed = checkNotNull(result)
        val work = completed.primal.size.toLong()
        val allowance = when {
            !rootGuidanceFits(work * Double.SIZE_BYTES) -> LpRootPointDisposition.STORAGE
            lpWorkAllowanceSpent(work) -> LpRootPointDisposition.LP_WORK
            else -> null
        }
        if (allowance != null) {
            if (rootPointObservationEnabled) {
                observeRootPoint(LpRootPointStage.COPY, allowance, relaxation.model, completed.primal)
            }
            return
        }
        val remaining = if (retainedRootEnabled) retainedRootRemainingWork() else rootPrimalWorkBudget()
        if ((retainedRootEnabled || remaining > 0L) && remaining <= work) {
            if (rootPointObservationEnabled) {
                observeRootPoint(LpRootPointStage.COPY, LpRootPointDisposition.ROOT_WORK,
                    relaxation.model, completed.primal)
            }
            return
        }
        val started = TimeSource.Monotonic.markNow()
        noteNodeOverhead(work)
        val primal = completed.primal.copyOf()
        if (cancellation()) {
            if (rootPointObservationEnabled) {
                observeRootPoint(LpRootPointStage.COPY, LpRootPointDisposition.CANCELLED,
                    relaxation.model, primal, completed.primal)
            }
            return
        }
        rootRoundingWarmStart = RootRoundingWarmStart(objective, relaxation, completed.basis, primal,
            sourceProblem = problem)
        if (rootPointObservationEnabled) {
            observeRootPoint(LpRootPointStage.COPY, LpRootPointDisposition.RETAINED,
                relaxation.model, primal, completed.primal)
        }
        sink.lp.observePrimalPhase("PRIMAL_LP_GUIDANCE", "RETAINED", started.elapsedNow().inWholeNanoseconds)
    }

    internal fun clearRootPrimalTargets(
        retainComponentValues: Boolean = false,
        retainRestartTargets: Boolean = false,
    ) {
        rootPrimalTargets = null
        if (!retainRestartTargets) restartRootTargets = null
        if (!retainComponentValues) rootComponentValues = null
    }

    internal fun restartRootPrimalTargets() {
        rootComponentValues?.restarted = true
        rootPrimalTargets?.let { restartRootTargets = it }
        clearRootPrimalTargets(retainComponentValues = true, retainRestartTargets = true)
    }

    internal fun prepareRootComponentValues(
        targets: RootPrimalTargets,
        cancellation: ExecutionControl,
    ): RootComponentValues? {
        rootComponentValues?.let { return it }
        val n = problem.numIntVars
        val bytes = rootComponentValueBytes(n)
        val work = 8L * n
        if (!rootComponentPreparationAllowed(targets, bytes, work) ||
            rootComponentPreparationWork(targets, bytes) < work || cancellation()
        ) return null
        noteNodeOverhead(work)
        val values = RootComponentValues(n)
        if (cancellation()) return null
        rootComponentValues = values
        return values
    }

    internal fun rootGuidanceFits(additionalBytes: Long): Boolean {
        val rounding = rootRoundingWarmStart
        val targets = rootPrimalTargets
        val roundingBytes = rounding?.primal?.size?.toLong()?.times(Double.SIZE_BYTES) ?: 0L
        val maskBytes = rounding?.knownColumns?.size?.toLong() ?: 0L
        val targetBytes = rootTargetBytes(targets, rounding) +
            if (restartRootTargets === targets) 0L else rootTargetBytes(restartRootTargets, rounding)
        val componentRoundingBytes = rounding?.componentRounding?.let {
            128L + (it.repair?.retainedBytes ?: 0L) +
                if (it.order === targets?.components || it.order === restartRootTargets?.components) 0L
                else it.order.retainedBytes
        } ?: 0L
        return roundingBytes + maskBytes + targetBytes + componentRoundingBytes +
            (rootComponentValues?.retainedBytes ?: 0L) +
            additionalBytes <= ROOT_PRIMAL_GUIDANCE_BYTES
    }

    private fun rootTargetBytes(targets: RootPrimalTargets?, rounding: RootRoundingWarmStart?): Long =
        targets?.let {
            ROOT_PRIMAL_TARGET_HEADER_BYTES + (it.intColumns.size.toLong() + it.booleanColumns.size) * Int.SIZE_BYTES +
                (if (it.coordinates === rounding?.primal) 0L else it.coordinates.size.toLong() * Double.SIZE_BYTES) +
                (if (it.knownColumns === rounding?.knownColumns) 0L else it.knownColumns?.size?.toLong() ?: 0L) +
                (it.components?.retainedBytes ?: 0L)
        } ?: 0L

    internal fun prepareRootComponentRounding(
        targets: RootPrimalTargets,
        order: RootComponentOrder,
        cancellation: ExecutionControl,
    ): RootComponentRounding? {
        val guide = rootRoundingWarmStart ?: return null
        guide.componentRounding?.let { return it }
        if (targets.coordinates !== guide.primal || targets.components !== order ||
            !rootComponentPreparationAllowed(targets, 128L, 8L) ||
            rootComponentPreparationWork(targets, 128L) < 8L || cancellation()
        ) return null
        noteNodeOverhead(8L)
        val pending = RootComponentRounding(order)
        if (cancellation()) return null
        guide.componentRounding = pending
        return pending
    }

    internal fun prepareRootComponentRepair(
        targets: RootPrimalTargets,
        pending: RootComponentRounding,
        cancellation: ExecutionControl,
    ): RootComponentRepair? {
        val guide = rootRoundingWarmStart ?: return null
        if (!rootComponentRepairWorkAvailable()) return null
        if (guide.componentRounding !== pending || targets.components !== pending.order ||
            targets.coordinates !== guide.primal
        ) return null
        val bytes = if (pending.repair == null) rootComponentRepairBytes(problem.numIntVars) else 0L
        val work = if (pending.repair == null) 9L * problem.numIntVars + 2L else 1L
        if (!rootComponentPreparationAllowed(targets, bytes, work) ||
            rootComponentPreparationWork(targets, bytes) < work || cancellation()
        ) return null
        noteNodeOverhead(work)
        val repair = pending.repair ?: RootComponentRepair(problem.numIntVars)
        if (cancellation()) return null
        pending.repair = repair
        repair.active = true
        return repair
    }

    internal fun rootComponentRepairWorkAvailable(): Boolean =
        retainedRootRemainingWork() > 0L &&
            retainedRootCumulativeWork() > saturatedAdd(primalPropagationWork, sink.lp.standaloneWork)

    // Numerical pivots spend the containing allowance, not the separate transport and construction cap.
    internal fun rootComponentPreparationAllowed(targets: RootPrimalTargets, bytes: Long, minimumWork: Long): Boolean =
        rootComponentPreparationDecline(targets, bytes, minimumWork) == null

    internal fun rootComponentPreparationDecline(
        targets: RootPrimalTargets,
        bytes: Long,
        minimumWork: Long,
    ): String? = when {
        rootPrimalTargets !== targets -> "EXPIRED_TARGETS"
        !rootGuidanceFits(bytes) -> "STORAGE"
        lpWorkAllowanceSpent(minimumWork) -> "LP_WORK"
        retainedRootCumulativeWork() < minimumWork -> "ROOT_WORK"
        SPARSE_LP_MAX_PREPARATION_WORK - minOf(SPARSE_LP_MAX_PREPARATION_WORK, totalOverheadOps) < minimumWork ->
            "PREPARATION_WORK"
        else -> null
    }

    internal fun rootComponentPreparationWork(targets: RootPrimalTargets, bytes: Long): Long =
        if (rootPrimalTargets !== targets || !rootGuidanceFits(bytes) || lpWorkAllowanceSpent(1L)) 0L
        else minOf(retainedRootRemainingWork(),
            SPARSE_LP_MAX_PREPARATION_WORK - minOf(SPARSE_LP_MAX_PREPARATION_WORK, totalOverheadOps))

    internal fun retainRootPrimalTargets(cancellation: ExecutionControl): Boolean {
        val guide = rootRoundingWarmStart ?: run {
            if (rootPointObservationEnabled) {
                observeRootPoint(LpRootPointStage.TARGETS, LpRootPointDisposition.NO_GUIDANCE)
            }
            return false
        }
        val coordinates = guide.primal ?: run {
            if (rootPointObservationEnabled) {
                observeRootPoint(LpRootPointStage.TARGETS, LpRootPointDisposition.NO_POINT, guide.relaxation.model)
            }
            return false
        }
        val mapBytes = (guide.relaxation.intColOf.size.toLong() + guide.relaxation.boolColOf.size) * Int.SIZE_BYTES
        val declined = when {
            !params.lpPlan.branching -> LpRootPointDisposition.BRANCH_DISABLED
            problem.numRealVars != 0 -> LpRootPointDisposition.REAL_VARIABLES
            guide.objective !== objective -> LpRootPointDisposition.OBJECTIVE
            coordinates.size != guide.relaxation.model.n -> LpRootPointDisposition.SHAPE
            guide.knownColumns != null && guide.knownColumns.size != coordinates.size -> LpRootPointDisposition.MASK
            !rootPrimalGuidanceMatches(guide) -> LpRootPointDisposition.OWNER
            cancellation() -> LpRootPointDisposition.CANCELLED
            !rootGuidanceFits(ROOT_PRIMAL_TARGET_HEADER_BYTES + mapBytes) -> LpRootPointDisposition.STORAGE
            lpWorkAllowanceSpent(1L) -> LpRootPointDisposition.LP_WORK
            retainedRootRemainingWork() <= 1L -> LpRootPointDisposition.ROOT_WORK
            else -> null
        }
        if (declined != null) {
            if (rootPointObservationEnabled) {
                observeRootPoint(LpRootPointStage.TARGETS, declined, guide.relaxation.model, coordinates,
                    auxiliary = guide.auxiliaryPoint, partial = guide.knownColumns != null)
            }
            return false
        }
        noteNodeOverhead(1L)
        // Transfer the private buffers; pinning state and basis remain owned by the rounding attempt.
        rootPrimalTargets = RootPrimalTargets(guide.relaxation.intColOf, guide.relaxation.boolColOf,
            coordinates, guide.knownColumns, auxiliary = guide.auxiliaryPoint)
        restartRootTargets = null
        sink.lp.observePrimalPhase("PRIMAL_VALUE_GUIDANCE", "RETAINED", 0L)
        if (guide.auxiliaryPoint) {
            sink.lp.observePrimalPhase("PRIMAL_VALUE_GUIDANCE", "AUXILIARY_ROOT_RETAINED", 0L)
        }
        return true
    }

    internal fun refreshRootPrimalTargets(session: PropagationSession, cancellation: ExecutionControl): Boolean {
        requireOpen()
        val started = TimeSource.Monotonic.markNow()
        val before = totalSolveWork()
        var outcome = "INELIGIBLE"
        try {
            if (session.problem !== problem || session.decisionLevel != 0 || problem.numRealVars != 0 ||
                !params.lpPlan.componentOwnership || !params.lpPlan.probe || !params.lpPlan.branching ||
                params.lpPlan.lbTreeSearch || rootPrimalTargets != null
            ) return false
            outcome = "CANCELLED"
            if (cancellation()) return false
            fun fresh(): Boolean {
                outcome = "BUSY_OWNER"
                if (rootRoundingWarmStart != null) return false
                outcome = "NO_ALLOWANCE"
                if (retainedRootRemainingWork() <= 1L) return false
                outcome = "NO_VIEW"
                val relaxer = lpRelaxer ?: return false
                val relaxation = nodeRelaxation(relaxer, session, lpGlobalCuts) ?: return false
                outcome = "CANCELLED"
                if (cancellation()) return false
                outcome = "STALE_OWNER"
                if (!ownsRootPrimalModel(relaxation.model)) return false
                retainRootPrimalOwner(relaxation)
                return try {
                    retainRootPartialPrimalGuidance(relaxation, cancellation)
                    retainRootPrimalTargets(cancellation).also {
                        outcome = if (it) "RETAINED" else "DECLINED"
                    }
                } finally {
                    rootRoundingWarmStart = null
                }
            }
            return fresh() || replayRootPrimalTargets(cancellation)
        } finally {
            sink.lp.observePrimalPhase("PRIMAL_RESTART_GUIDANCE", outcome,
                started.elapsedNow().inWholeNanoseconds, totalSolveWork() - before)
        }
    }

    private fun replayRootPrimalTargets(cancellation: ExecutionControl): Boolean {
        val saved = restartRootTargets ?: return false
        val started = TimeSource.Monotonic.markNow()
        val before = totalSolveWork()
        var outcome = "ALLOWANCE_DECLINED"
        try {
            if (rootPrimalTargets != null || saved.intColumns.size != problem.numIntVars ||
                saved.booleanColumns.size != problem.numBoolVars ||
                !rootGuidanceFits(ROOT_PRIMAL_TARGET_HEADER_BYTES) || lpWorkAllowanceSpent(1L) ||
                retainedRootRemainingWork() <= 1L || cancellation()
            ) return false
            noteNodeOverhead(1L)
            outcome = "CANCELLED"
            if (cancellation()) return false
            // A fresh handle expires queued readers while the engine keeps its own value buffers.
            val replay = RootPrimalTargets(saved.intColumns, saved.booleanColumns, saved.coordinates,
                saved.knownColumns, auxiliary = saved.auxiliary)
            replay.components = saved.components
            replay.componentOrderAttempted = saved.components != null
            replay.components?.offered = false
            replay.replayed = true
            rootPrimalTargets = replay
            restartRootTargets = null
            outcome = "RETAINED"
            return true
        } finally {
            sink.lp.observePrimalPhase("PRIMAL_RESTART_REPLAY", outcome,
                started.elapsedNow().inWholeNanoseconds, totalSolveWork() - before)
        }
    }

    internal fun ownsRootPrimalModel(model: LpModel): Boolean = retainedRootEnabled &&
        cpAdapter.currentModel === model && model.exactState != null &&
        propagator.state === model.exactState && model.exactState.depth == 0

    private fun rootPrimalGuidanceMatches(guide: RootRoundingWarmStart): Boolean {
        if (!retainedRootEnabled) return false
        return if (guide.auxiliaryPoint) guide.sourceProblem === problem && guide.knownColumns == null
        else retainedRootPrimalStateMatches(guide.relaxation)
    }

    private fun retainedRootPrimalStateMatches(relaxation: LpRelaxation): Boolean {
        val retained = rootRoundingWarmStart ?: return false
        val state = relaxation.model.exactState ?: return false
        return retainedRootEnabled && retained.objective === objective && retained.relaxation === relaxation &&
            propagator.state === state && state.depth == 0
    }

    internal fun retainRootPrimalOwner(relaxation: LpRelaxation) {
        if (!params.lpPlan.probe || !ownsRootPrimalModel(relaxation.model) ||
            rootRoundingWarmStart?.primal != null || lpWorkAllowanceSpent(1L)
        ) return
        noteNodeOverhead(1L)
        rootRoundingWarmStart = RootRoundingWarmStart(objective, relaxation, sourceProblem = problem)
        sink.lp.observePrimalPhase("PRIMAL_LP_GUIDANCE", "OWNER_RETAINED", 0L)
        if (rootPointObservationEnabled) {
            observeRootPoint(LpRootPointStage.OWNER, LpRootPointDisposition.RETAINED, relaxation.model)
        }
    }

    internal fun retainRootPartialPrimalGuidance(
        relaxation: LpRelaxation,
        component: ComponentLpSolverCapability?,
        cancellation: ExecutionControl,
    ) {
        if (!params.lpPlan.componentOwnership || component == null) return
        retainPartialPrimalGuidance(relaxation, cancellation, "PARTIAL_RETAINED") {
            component.partialPrimalGuidance(cancellation)
        }
    }

    internal fun retainRootPartialPrimalGuidance(relaxation: LpRelaxation, cancellation: ExecutionControl) {
        if (!params.lpPlan.componentOwnership) return
        sink.lp.observePrimalPhase("PRIMAL_LP_GUIDANCE", "PARTIAL_OWNER_ATTEMPTED", 0L)
        var ownerState = "NOT_READ"
        val outcome = retainPartialPrimalGuidance(relaxation, cancellation, "PARTIAL_OWNER_RETAINED",
            retainedOwnerRead = true) {
            ownerState = propagator.primalGuidanceState
            propagator.partialPrimalGuidance(cancellation)
        }
        sink.lp.observePrimalPhase("PRIMAL_LP_GUIDANCE", "PARTIAL_OWNER_${outcome.name}_$ownerState", 0L)
    }

    private enum class PartialPrimalRead {
        DISABLED,
        CONTINUOUS_SOURCE,
        STALE_OWNER,
        CANCELLED,
        COMPLETE_GUIDANCE,
        PINNING_GUIDANCE,
        NO_ALLOWANCE,
        NO_COORDINATES,
        INVALID_SHAPE,
        RETAINED,
    }

    private inline fun retainPartialPrimalGuidance(
        relaxation: LpRelaxation,
        cancellation: ExecutionControl,
        outcome: String,
        retainedOwnerRead: Boolean = false,
        read: () -> LpPrimalGuidance?,
    ): PartialPrimalRead {
        if (!params.lpPlan.probe) return PartialPrimalRead.DISABLED
        if (problem.numRealVars != 0) return PartialPrimalRead.CONTINUOUS_SOURCE
        val currentOwner = ownsRootPrimalModel(relaxation.model) ||
            (retainedOwnerRead && retainedRootPrimalStateMatches(relaxation))
        if (!currentOwner) return PartialPrimalRead.STALE_OWNER
        if (cancellation()) return PartialPrimalRead.CANCELLED
        val previous = rootRoundingWarmStart
        if (previous?.primal != null && previous.knownColumns == null) return PartialPrimalRead.COMPLETE_GUIDANCE
        if (previous != null && previous.primal != null && previous.objective === objective &&
            previous.sourceProblem === problem && previous.relaxation === relaxation &&
            rootPrimalTargets?.coordinates === previous.primal && !previous.roundingComplete &&
            previous.componentRounding != null && previous.pinning?.fixpointCancelled == false
        ) {
            sink.lp.observePrimalPhase("PRIMAL_CP_GUIDANCE", "REFRESH_RETAINED", 0L)
            return PartialPrimalRead.PINNING_GUIDANCE
        }
        val model = relaxation.model
        val work = partialPrimalGuidanceWork(model) ?: return PartialPrimalRead.NO_ALLOWANCE
        val started = TimeSource.Monotonic.markNow()
        noteNodeOverhead(work)
        val guidance = read() ?: return PartialPrimalRead.NO_COORDINATES
        if (guidance.coordinates.size != model.n || guidance.known.size != model.n) {
            return PartialPrimalRead.INVALID_SHAPE
        }
        if (cancellation()) return PartialPrimalRead.CANCELLED
        rootRoundingWarmStart = RootRoundingWarmStart(objective, relaxation,
            primal = guidance.coordinates, knownColumns = guidance.known, sourceProblem = problem)
        sink.lp.observePrimalPhase("PRIMAL_LP_GUIDANCE", outcome, started.elapsedNow().inWholeNanoseconds)
        return PartialPrimalRead.RETAINED
    }

    private fun partialPrimalGuidanceWork(model: LpModel): Long? {
        val work = 8L * model.n + 2L * model.m
        val bytes = model.n.toLong() * (Double.SIZE_BYTES + 1L)
        if (!rootGuidanceFits(bytes) || lpWorkAllowanceSpent(work) ||
            retainedRootRemainingWork() <= work
        ) return null
        return work
    }

    internal fun retainRoundingPrimalGuidance(
        relaxation: LpRelaxation,
        result: FloatLpResult,
        guidanceObjective: LinearObjective,
        sourceProblem: Problem? = null,
    ) {
        if (!params.lpPlan.probe || !result.optimal ||
            !rootGuidanceFits(result.primal.size.toLong() * Double.SIZE_BYTES) || lpWorkAllowanceSpent(1L)
        ) return
        val remaining = rootPrimalWorkBudget()
        if (remaining > 0L && remaining <= 1L) return
        if (retainedRootEnabled && SPARSE_LP_MAX_WORK - minOf(SPARSE_LP_MAX_WORK, totalSolveOps) <= 1L) return
        val started = TimeSource.Monotonic.markNow()
        // The auxiliary solver has closed; its completed output buffer belongs to this private worker.
        // Pause bookkeeping preserves it while future pinning polls the next invocation's token.
        noteNodeOverhead(1L)
        rootRoundingWarmStart = RootRoundingWarmStart(guidanceObjective, relaxation, result.basis, result.primal,
            sourceProblem = sourceProblem, auxiliaryPoint = true)
        sink.lp.observePrimalPhase("PRIMAL_LP_GUIDANCE", "RETAINED", started.elapsedNow().inWholeNanoseconds)
    }

    internal fun observeSparseTrial(solver: LpSolver) {
        if (sparseTrialActive) sink.lp.sparseTrial = sink.lp.sparseTrial + solver.trialProgress
    }

    internal fun observeSparsePausedProgress() {
        if (!sparseTrialActive) return
        val progress = propagator.pausedTrialProgress
        if (progress.isEmpty()) return
        val previous = sink.lp.sparseTrial
        sink.lp.sparseTrial = buildMap {
            putAll(previous)
            for ((key, value) in progress) {
                val field = "Paused$key"
                put(field, maxOf(previous[field] ?: 0L, value))
            }
        }
    }

    internal fun rootCertificationObserver(): LpCertificationObserver {
        val observer = sink.lp.certificationObserver(LpRoute.ROOT)
        if (!retainedRootEnabled) return observer
        return object : LpCertificationObserver by observer {
            override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                observer.observe(certifier, success, cost)
                if (cost is LpCertifierCost.Metered) chargeWork(cost.work)
            }
        }
    }

    internal fun observeRootCutAccounting(candidates: Int, selected: Int, active: Int) {
        sink.lp.observeCutAccounting(candidates, selected, active)
    }

    internal fun <T> observeRootCutBuild(selected: Int, build: () -> T): T = sink.lp.observeCutBuild(selected, build)

    // Preparation resolves lpConfig into lpPlan here; callers carry only the intent, never a resolved copy.
    var params: LpParams = params0
        private set

    internal val pricingOptions: LpPricingOptions
        get() = LpPricingOptions(params.zeroObjectivePricing, params.randomSeed ?: 0L,
            if (retainedRootEnabled) SPARSE_LP_MAX_FACTOR_ENTRIES else Long.MAX_VALUE,
            if (retainedRootEnabled) SPARSE_LP_MAX_FACTOR_WORK else Long.MAX_VALUE)

    internal val retainedRootEnabled: Boolean get() = sparseTrialActive || params.lpPlan.componentOwnership
    internal val automaticSparseTrial: Boolean get() = sparseTrialActive && !sparseTrialRequested

    private val auxiliarySources = LpAuxiliarySources()
    private var structuralCutSupport = params0.lpPlan.cuts || params0.lpPlan.circuit

    internal val ordinaryCutSeparation: Boolean get() = !structuralCutSupport

    internal fun cutSeparationSupported(
        relaxation: LpRelaxation,
        cancellation: ExecutionControl,
        root: Boolean,
    ): Boolean {
        if (cancellation()) return false
        if (structuralCutSupport) return recordCutSupport(true)
        if (relaxation.sourceMap == null) return recordCutSupport(false)
        val model = relaxation.model
        val exact = model.exactState?.model
        for (column in 0 until model.n) {
            cancellation.charge(1L)
            if (root) noteRootOverhead(1L) else noteNodeOverhead(1L)
            if (model.colContinuous[column] || exact?.column(column)?.integral == false) return recordCutSupport(false)
            if ((column + 1) % CONSTRUCTION_BATCH_SIZE == 0 && cancellation()) return false
        }
        return if (cancellation()) false else recordCutSupport(true)
    }

    private fun recordCutSupport(supported: Boolean): Boolean {
        val families = lpSeparators.mapTo(HashSet()) { it.family }
        if (params.lpPlan.gomoryEnabled) families.add(CutFamily.GOMORY)
        if (params.lpPlan.mirEnabled) families.add(CutFamily.MIR)
        for (family in families) {
            sink.lp.cutLifecycle.event(family, "APPLICABILITY",
                if (supported) "SUPPORTED" else "UNSUPPORTED")
        }
        lpLadder.setCutsSupported(supported)
        return supported
    }

    private var elementIndexes: Set<Int>? = null

    private fun buildRelaxer(
        plan: LpPlan,
        deferred: Boolean = false,
    ): CpToLpRelaxation? =
        if (plan.bounding) {
            CpToLpRelaxation(
                problem,
                objective,
                elementHull = plan.element,
                tableHull = plan.table,
                cumulative = plan.cumulative,
                diffn = plan.diffn,
                cumulativeTimeIndexed = plan.cumulativeTimeIndexed,
                nValueHull = plan.nValue,
                regularHull = plan.regular,
                mddHull = plan.mdd,
                gccCountHull = plan.gccCount,
                circuitArcs = plan.circuit,
                realResidual = plan.realResidual,
                linMaxTightFace = plan.linMaxTightFace,
                productMcCormick = plan.productMcCormick,
                booleanRlt = plan.booleanRlt,
                auxiliarySources = auxiliarySources,
                deferred = deferred,
                projections = projections,
                elementIndexes = elementIndexes,
                templateStats = sink.lp,
                preparationCancellation = params.cancellation,
                reuseSourceTemplates = sourcePreparation != LpSourcePreparation.DISABLED,
                reuseTemplateIndexes = sourcePreparation != LpSourcePreparation.OBJECT,
                reuseTemplateMetadata = sourcePreparation == LpSourcePreparation.ADMITTED,
                earnTemplatePreparation = !retainedRootEnabled && !eagerSourcePreparation &&
                    sourcePreparation == LpSourcePreparation.ADMITTED,
                omitBoundRows = !retainedRootEnabled && sourcePreparation == LpSourcePreparation.ADMITTED,
                onTemplateWork = ::noteNodeOverhead,
            )
        } else {
            null
        }

    internal fun primalRelaxer(
        objective: LinearObjective,
        source: Problem = problem,
        selected: PreparedFactorProjections? = projections,
    ): CpToLpRelaxation = CpToLpRelaxation(source, objective, projections = selected, templateStats = sink.lp,
        reuseSourceTemplates = sourcePreparation != LpSourcePreparation.DISABLED,
        reuseTemplateIndexes = sourcePreparation != LpSourcePreparation.OBJECT,
        reuseTemplateMetadata = sourcePreparation == LpSourcePreparation.ADMITTED,
        earnTemplatePreparation = !eagerSourcePreparation && sourcePreparation == LpSourcePreparation.ADMITTED,
        omitBoundRows = sourcePreparation == LpSourcePreparation.ADMITTED,
        onTemplateWork = ::noteNodeOverhead)

    var lpRelaxer: CpToLpRelaxation? = null
        private set

    var lpSeparators: List<CutSeparator> = emptyList()
        private set

    // Source premises keep local cuts dormant until their complete guards hold again.
    val cutPool = CutPool(
        prepareSources = sourcePreparation == LpSourcePreparation.ADMITTED,
        cancellation = params.cancellation,
        onPreparationWork = ::noteNodeOverhead,
        observe = { family, stage, outcome -> sink.lp.cutLifecycle.event(family, stage, outcome) },
    )

    val lpGlobalCuts: List<Cut> get() = cutPool.cuts().filter { it.global }

    // Cut sharing maps through the persistent relaxation's fixed column layout, so it is a no-op until one
    // exists. Imported cuts are globally valid and the next node selects the violated subset, so no base
    // invalidation is needed.
    internal fun exchangeCuts(exchange: CutExchange) {
        val relaxation = persistentRelaxation ?: return
        exchange.exchange(
            object : CutSharing {
                override fun exportGlobalCuts(): List<SharedCut> = cutPool.exportGlobalCuts()

                override fun importCuts(cuts: List<SharedCut>, origins: IntArray) {
                    for (i in cuts.indices) cuts[i].toCut(relaxation)?.let { cutPool.add(it, relaxation, origins[i]) }
                }

                override fun drainImportUses(action: (origin: Int, uses: Long) -> Unit) =
                    cutPool.drainImportUses(action)
            },
        )
    }

    fun recordSearchCuts(cuts: List<Cut>, primal: DoubleArray, relaxation: LpRelaxation, session: PropagationSession) {
        val sources = relaxation.sourceMap?.withCpBounds(relaxation.model, session, ::noteSourceWork)
        val active = relaxation.withModel(relaxation.model, sources)
        sources?.let(cutPool::remap)
        var added = 0
        for (c in cuts) if (cutPool.add(c, active)) added++
        if (added == 0) return
        if (cutPool.size > cutPool.maxCuts) {
            cutPool.observe(primal)
            cutPool.retainMostActive()
        }
    }
    private var lagBound: LagrangianBound? = null
    private var energeticBound: CumulativeEnergeticBound? = null
    private var cumulativeFlowBound: CumulativeFlowBound? = null
    private var stripEnergyBound: StripEnergyMakespanBound? = null

    internal fun stripEnergyFloor(
        session: PropagationSession,
        cancellation: ExecutionControl,
        charge: (Long) -> Unit,
    ): StripEnergyFloor? = stripEnergyBound?.floor(session, cancellation, charge)

    // `(v, g, r)` when the objective variable is defined by `a·v + Σ cⱼ·xⱼ = b` with `|a| = 1` and
    // `g = gcd(cⱼ) > 1`, so `v ≡ r (mod g)` in every solution and an LP bound on `v` rounds up to residue `r`.
    internal val objectiveModulus: Triple<Int, Long, Long>? by lazy { computeObjectiveModulus() }

    private fun computeObjectiveModulus(): Triple<Int, Long, Long>? {
        val v = objective.singleIntObjective()?.varId ?: return null
        var best: Triple<Int, Long, Long>? = null
        for (f in problem.factors) {
            if (f !is Linear || !f.isPlainIntegerRow || f.op != LinearOp.EQ) continue
            val row = f.integerConstants ?: continue
            val vi = f.vars.indexOf(v)
            if (vi < 0) continue
            val a = row.coeff(vi)
            if (a != 1L && a != -1L) continue
            var magnitude = 0uL
            for (j in f.vars.indices) {
                // The magnitude 2^63 round-trips through Long.MIN_VALUE when the fold continues.
                if (j != vi) magnitude = gcdMagnitude(magnitude.toLong(), row.coeff(j))
            }
            if (magnitude <= 1uL || magnitude > Long.MAX_VALUE.toULong()) continue
            val g = magnitude.toLong()
            // a = ±1 ⇒ v ≡ a·b (mod g). Keep the largest modulus (tightest rounding).
            if (best != null && g <= best.second) continue
            val residue = (a * row.bound.mod(g)).mod(g)
            best = Triple(v, g, residue)
        }
        return best
    }

    private var lpCheckCounter = 0

    // The count-based lpLadder needs a warmup window of solves to demote, so it cannot shed an LP whose
    // single solve spends the whole budget. The cumulative work allowance can; each solve is capped at what
    // is left of it.
    private val lpEffortGovernor = LpEffortGovernor(
        opsPerNodeCap = params.lpPlan.boundMaxOpsPerNode,
        workAllowance = lpWorkAllowance(params.solveBudgetMillis, params.lpPlan.lpWorkBudgetFraction).let {
            if (sparseTrialRequested) minOf(it.takeIf { work -> work > 0L } ?: SPARSE_LP_MAX_WORK,
                SPARSE_LP_MAX_WORK) else it
        },
        warmupSolves = LpEffortLadder.DEFAULT_WARMUP,
    )
    private val componentReuseFunded = componentReuseFundingAvailable(lpEffortGovernor.remainingWork(),
        params.componentReuseWorkHorizon, params.cancellation.deadline() != null)
    private val nodeQueryFunding = LpNodeQueryFunding(params.lpPlan.boundMaxOpsPerNode,
        LpEffortLadder.DEFAULT_WARMUP)
    private val startupQueryFunding = LpNodeQueryFunding(params.lpPlan.boundMaxOpsPerNode,
        LpEffortLadder.DEFAULT_WARMUP)
    private var nodeWorkFunding = nodeQueryFunding
    private var chargeUnfinishedRootDebt = false
    private var lateStartupRemaining: Long? = null
    private var chargeLateStartup = false
    private var nodeQueryStartWork = 0L
    private var initialNodeConsulted = false
    private var initialComponentOwner: Any? = null
    private var initialRootOverdrawn = false
    private var initialRootHasBasis = false
    private val componentNodeCadence = LpComponentNodeCadence()
    private val componentOffers = LpComponentOfferBudget { sink.lp.observeComponentDeferredWork(it) }
    internal var nodeQueryDeferred = false
        private set
    private val admitNodeQuery: (Boolean) -> Boolean = { retained ->
        val usesStartupCredit = retained && componentCreditApplies() && componentStartupCreditAvailable()
        if (usesStartupCredit && initialRootOverdrawn) {
            nodeWorkFunding = startupQueryFunding
            chargeUnfinishedRootDebt = !initialRootHasBasis
        }
        chargeLateStartup = usesStartupCredit && !initialRootOverdrawn
        if (chargeLateStartup && lateStartupRemaining == null) {
            lateStartupRemaining = componentReusePreparationWork(lpEffortGovernor.remainingWork())
        }
        var admitted = nodeWorkFunding.available || chargeLateStartup
        if (admitted && retained && !componentOffers.claim()) {
            observeComponentDeferral(afterPreparation = true)
            admitted = false
        }
        if (admitted && usesStartupCredit && initialRootHasBasis) initialComponentOwner = null
        nodeQueryDeferred = !admitted
        admitted
    }

    private val automaticComponentReuse: Boolean
        get() = params.lpPlan.componentReuse && componentReuseFunded && !sparseTrialActive
    internal val automaticRootPumpComponents: Boolean
        get() = automaticComponentReuse && !params.lpPlan.componentOwnership && !params.lpPlan.realResidual &&
            problem.numRealVars == 0 && problem.numBoolVars == 0

    private fun automaticNodeComponentOwner(session: PropagationSession): Any? =
        if (automaticComponentReuse && !params.lpPlan.componentOwnership && !params.lpPlan.realResidual &&
            cutPool.size == 0 && cpAdapter.hasFixedNodeLayout(session)
        ) propagator.componentOwnerIdentity else null

    private class SettledRetainedRoot(
        val owner: Any,
        val cutoff: Double,
        val fixingCutoffBits: Long,
        val objectiveVar: Int,
        val objectiveAscending: Boolean,
        val confirmed: Boolean,
        val hasIncumbent: Boolean,
        val baseModel: ExactLpModel,
        val rows: LpScopedRows,
        val assertions: List<LpBoundAssertion>,
    )

    private var settledRetainedRoot: SettledRetainedRoot? = null
    private var confirmingRetainedRoot: SettledRetainedRoot? = null
    private var expensiveRetainedRootOwner: Any? = null

    private fun forgetRetainedRoot() {
        settledRetainedRoot = null
        confirmingRetainedRoot = null
        expensiveRetainedRootOwner = null
    }

    internal fun deferSettledRetainedRoot(
        session: PropagationSession, model: LpModel, cutoff: Double, objectiveVar: Int, objectiveAscending: Boolean,
    ): Boolean {
        if (session.decisionLevel != 0) return false
        confirmingRetainedRoot = null
        val root = settledRetainedRoot ?: return false
        val state = model.exactState
        if (root.owner !== automaticNodeComponentOwner(session) || state == null || state.depth != 0 ||
            state !== propagator.state || propagator.floatPaused ||
            root.cutoff != cutoff || root.fixingCutoffBits != fixingCutoff.toBits() ||
            root.objectiveVar != objectiveVar || root.objectiveAscending != objectiveAscending ||
            root.hasIncumbent != hasComponentHintIncumbent() ||
            root.baseModel !== state.baseModel || root.rows !== state.rows ||
            root.assertions.size != state.assertionView.size
        ) {
            settledRetainedRoot = null
            return false
        }
        val assertions = state.assertionView
        noteNodeOverhead(if (root.assertions === assertions) 1L else 1L + assertions.size)
        if (root.assertions != assertions) {
            settledRetainedRoot = null
            return false
        }
        if (!root.hasIncumbent && expensiveRetainedRootOwner !== root.owner && !root.confirmed) {
            confirmingRetainedRoot = root
            return false
        }
        sink.lp.observeComponentQueryDeferral(afterPreparation = true)
        return true
    }

    internal fun recordSettledRetainedRoot(
        session: PropagationSession, model: LpModel, cutoff: Double, objectiveVar: Int, objectiveAscending: Boolean,
    ) {
        if (session.decisionLevel != 0 || cutoff.isNaN() || !numericalDeductions) {
            return
        }
        val owner = automaticNodeComponentOwner(session) ?: return
        val state = model.exactState?.takeIf { it.depth == 0 } ?: return
        if (state !== propagator.state || propagator.floatPaused || params.cancellation()) return
        val hasIncumbent = hasComponentHintIncumbent()
        if (!hasIncumbent && nodeQueryFunding.spendsWarmupBudget(pendingSolveOps)) expensiveRetainedRootOwner = owner
        val fixingBits = fixingCutoff.toBits()
        val previous = confirmingRetainedRoot
        confirmingRetainedRoot = null
        noteNodeOverhead(1L + state.assertionView.size)
        val confirmed = previous != null && previous.owner === owner && previous.cutoff == cutoff &&
            previous.fixingCutoffBits == fixingBits && previous.objectiveVar == objectiveVar &&
            previous.objectiveAscending == objectiveAscending && previous.hasIncumbent == hasIncumbent &&
            previous.baseModel === state.baseModel && previous.rows === state.rows &&
            previous.assertions == state.assertionView
        settledRetainedRoot = SettledRetainedRoot(
            owner, cutoff, fixingBits, objectiveVar, objectiveAscending, confirmed, hasIncumbent,
            state.baseModel, state.rows, state.assertionView,
        )
    }

    private fun fundsComponentOffers(session: PropagationSession): Boolean =
        session.decisionLevel > 0 && automaticComponentReuse &&
            !params.lpPlan.componentOwnership && !params.lpPlan.realResidual

    internal fun queryAdmissionFor(session: PropagationSession, strictSourceCheck: Boolean): ((Boolean) -> Boolean)? {
        nodeQueryDeferred = false
        return admitNodeQuery.takeIf { !strictSourceCheck && fundsComponentOffers(session) }
    }

    private fun componentCreditApplies(): Boolean {
        val root = initialComponentOwner ?: return false
        return root === propagator.componentOwnerIdentity && !hasComponentHintIncumbent()
    }

    private fun componentStartupCreditAvailable(): Boolean = if (initialRootOverdrawn) {
        startupQueryFunding.available
    } else {
        !nodeQueryFunding.available && lateStartupRemaining != 0L
    }

    private fun workSinceNodeQueryStart(): Long =
        if (totalSolveOps == Long.MAX_VALUE) Long.MAX_VALUE else totalSolveOps - nodeQueryStartWork

    private fun lateStartupQueryWorkAllowance(): Long? {
        if (!chargeLateStartup) return null
        val remaining = lateStartupRemaining ?: return null
        return (remaining - workSinceNodeQueryStart()).coerceAtLeast(0L)
    }

    private fun chargeLateStartupWork(work: Long) {
        val remaining = lateStartupRemaining ?: return
        lateStartupRemaining = if (nodeQueryFunding.spendsWarmupBudget(work)) {
            0L
        } else {
            (remaining - work).coerceAtLeast(0L)
        }
    }

    private fun emptyScopeCharge(componentOwner: Any?, width: Long): Long =
        if (initialRootOverdrawn && !initialRootHasBasis && componentOwner != null &&
            componentOwner === initialComponentOwner && hasComponentHintIncumbent()
        ) 1L else width

    private fun recordInitialNodeConsultation(depth: Int, outcome: LpNodeOutcome) {
        if (initialNodeConsulted || pendingSolveOps <= 0L) return
        initialNodeConsulted = true
        val overdrawn = !nodeQueryFunding.available
        val hasBasis = outcome.basis != null
        initialComponentOwner = propagator.componentOwnerIdentity.takeIf {
            depth == 0 && automaticComponentReuse && numericalDeductions && !params.lpPlan.componentOwnership &&
                !params.lpPlan.realResidual && !outcome.prune && (!hasBasis || overdrawn)
        }
        initialRootOverdrawn = initialComponentOwner != null && overdrawn
        initialRootHasBasis = initialComponentOwner != null && hasBasis
    }

    private fun shouldRunComponentNode(session: PropagationSession, cutoff: Double): Boolean {
        val owner = automaticNodeComponentOwner(session)
        if (owner != null && numericalDeductions && session.decisionLevel > 0 && !componentOffers.available) {
            observeComponentDeferral(afterPreparation = false)
            return false
        }
        return componentNodeCadence.shouldRun(owner, cutoff)
    }

    private fun observeComponentDeferral(afterPreparation: Boolean) {
        componentOffers.observeDeferral()
        sink.lp.observeComponentQueryDeferral(afterPreparation)
    }

    private var componentFundingDeclineObserved = false

    private val lpWorkBudget = LpWorkBudget(
        minOps = MIN_NODE_WORK_OPS,
        maxOps = MAX_NODE_WORK_OPS,
        initialOps = INITIAL_NODE_WORK_OPS,
    )

    // Also gates the degeneracy count the adaptive budget needs.
    internal val adaptiveWork: Boolean get() = params.lpPlan.boundAdaptiveWork

    internal fun retainedRootRemainingWork(): Long {
        var remaining = retainedRootCumulativeWork()
        val offered = rootWorkAllowance()
        lastRootWorkOffer = offered
        offered?.let { remaining = minOf(remaining, it.coerceAtLeast(0L)) }
        return remaining
    }

    internal fun rootQueryStopView(): String {
        val rootCap = minOf(params.lpPlan.rootMaxWork.takeIf { it > 0L } ?: SPARSE_LP_MAX_WORK,
            SPARSE_LP_MAX_WORK)
        val rootSpent = totalSolveOps >= rootCap ||
            workSpentExceeds(params.lpPlan.rootMaxWork, sink.lp.standaloneWork)
        val lpState = if (lpWorkAllowanceSpent(sink.lp.standaloneWork)) "LP_SPENT" else "LP_OPEN"
        val rootState = if (rootSpent) "ROOT_SPENT" else "ROOT_OPEN"
        val offered = lastRootWorkOffer
        val offerState = when {
            offered == null -> "OFFER_NONE"
            offered <= 0L -> "OFFER_SPENT"
            else -> "OFFER_OPEN"
        }
        val cursorState = if (propagator.floatPaused) "PAUSED" else "UNPAUSED"
        return "${lpState}_${rootState}_${offerState}_$cursorState"
    }

    internal fun retainedRootCumulativeWork(): Long {
        val requested = params.lpPlan.rootMaxWork
        val cap = if (requested > 0L) minOf(requested, SPARSE_LP_MAX_WORK) else SPARSE_LP_MAX_WORK
        var remaining = (cap - minOf(cap, totalSolveOps)).coerceAtLeast(0L)
        lpEffortGovernor.remainingWork()?.let { remaining = minOf(remaining, it) }
        return remaining
    }

    internal fun nodeWorkBudget(): Long {
        if (sparseRootWork) return retainedRootRemainingWork().coerceAtLeast(1L)
        val budget = when {
            !adaptiveWork -> 0L
            lpEffortGovernor.isDemoted -> MIN_NODE_WORK_OPS
            else -> lpWorkBudget.ops()
        }
        // A solve limit of 0 means unbounded, so a spent allowance still leaves one operation.
        val remaining = lpEffortGovernor.remainingWork()?.coerceAtLeast(1L) ?: return budget
        return if (budget == 0L) remaining else minOf(budget, remaining)
    }

    internal fun nodeQueryWorkBudget(): Long? {
        if (sparseRootWork) return minOf(retainedRootRemainingWork().coerceAtLeast(1L),
            if (adaptiveWork) lpWorkBudget.ops() else SPARSE_LP_MAX_WORK)
        val offered = nodeWorkAllowance()?.coerceAtLeast(1L) ?: return null
        val containing = nodeWorkBudget()
        return if (containing == 0L) offered else minOf(containing, offered)
    }

    internal fun scopedNodeAllowance(): Long? = if (scopedSearch) nodeWorkAllowance() else null

    internal fun retainedNodeQueryAllowance(): Long? {
        val startup = lateStartupQueryWorkAllowance()
        val scoped = scopedNodeAllowance() ?: return startup
        return startup?.let { minOf(it, scoped) } ?: scoped
    }

    internal fun nodePreparationWorkBudget(): Long = if (sparseRootWork) {
        retainedRootCumulativeWork().coerceAtLeast(1L)
    } else if (automaticComponentReuse && !params.lpPlan.componentOwnership) {
        val grant = componentReusePreparationWork(lpEffortGovernor.remainingWork())
        scopedNodeAllowance()?.let { minOf(it.coerceAtLeast(1L), grant) } ?: grant
    } else ordinaryNodePreparationWorkBudget()

    private fun ordinaryNodePreparationWorkBudget(): Long = if (sparseRootWork) {
        retainedRootCumulativeWork().coerceAtLeast(1L)
    } else if (ordinarySeparateNodePreparation) {
        val containing = lpEffortGovernor.remainingWork()?.coerceAtLeast(1L) ?: if (params.lpPlan.componentOwnership) {
            retainedRootRemainingWork().coerceAtLeast(1L)
        } else nodeWorkBudget()
        val offered = nodeWorkAllowance()?.coerceAtLeast(1L)
        when {
            offered == null -> containing
            containing == 0L -> offered
            else -> minOf(containing, offered)
        }
    } else nodeWorkBudget()

    internal fun rootPrimalWorkBudget(additionalWork: Long = 0L): Long =
        rootPrimalRemainingWork(additionalWork)?.coerceAtLeast(1L) ?: 0L

    internal fun rootSliceWorkAllowance(): Long? = rootWorkAllowance()?.coerceAtLeast(0L)

    internal fun rootPrimalRemainingWork(additionalWork: Long = 0L): Long? {
        val root = params.lpPlan.rootMaxWork.takeIf {
            it > 0L && params.lpPlan.rootBudgetFraction > 0.0
        }?.let { (it - minOf(it, totalSolveOps) - minOf(it, additionalWork)).coerceAtLeast(0L) }
        val remaining = lpEffortGovernor.remainingWork()?.let { (it - additionalWork).coerceAtLeast(0L) }
        return when {
            root == null -> remaining
            remaining == null -> root
            else -> minOf(root, remaining)
        }
    }

    internal fun rootPrimalQueryWorkBudget(additionalWork: Long = 0L): Long? {
        val remaining = rootPrimalRemainingWork(additionalWork)
        val offered = rootSliceWorkAllowance()
        return when {
            remaining == null -> offered
            offered == null -> remaining
            else -> minOf(remaining, offered)
        }
    }

    internal fun rootPumpRemainingWork(additionalWork: Long = 0L): Long? =
        rootPrimalRemainingWork(saturatedAdd(additionalWork, sink.lp.standaloneWork))

    internal fun isEngineRootScope(targetObjective: LinearObjective, sourceProblem: Problem?): Boolean =
        targetObjective === objective && sourceProblem === problem

    private var lastRootWorkOffer: Long? = null

    // Work the current node's LP has charged, across its base, cut-augmented and recovery solves.
    private var pendingSolveOps = 0L
    private var nodeWorkStoppedAfterProgress = false

    internal fun noteSolveOps(ops: Long) {
        pendingSolveOps = saturatedAdd(pendingSolveOps, ops)
        chargeWork(ops)
    }

    private fun chargeWork(ops: Long) {
        containingWork(ops)
        totalSolveOps = saturatedAdd(totalSolveOps, ops)
        lpEffortGovernor.chargeWork(ops)
        if (lpEffortGovernor.allowanceSpent) sink.lp.observeWorkAllowanceSpent()
    }

    // Work charged since this engine was built, across every solve including the one-shot root work.
    private var totalSolveOps = 0L
    private var totalOverheadOps = 0L

    internal fun totalSolveWork(): Long = totalSolveOps

    fun ownsCheckedBranchPoint(model: LpModel): Boolean =
        numericalDeductions && propagator.ownsCheckedBranchPoint(model)

    internal fun pendingNodeSolveWork(): Long = pendingSolveOps

    fun numericalBranchProbeAllowance(): Long =
        minOf(nodeQueryWorkBudget() ?: Long.MAX_VALUE, nodeWorkAllowance() ?: Long.MAX_VALUE,
            lpEffortGovernor.remainingWork() ?: Long.MAX_VALUE)

    fun checkNumericalBranch(
        model: LpModel, column: Int, split: Long, allowance: Long, directions: LpProbeDirections,
        retainDeductions: Boolean, observe: (LpProbeMetrics) -> Unit,
    ): LpNumericalDirectionalBounds? {
        if (!ownsCheckedBranchPoint(model)) return null
        val work = minOf(allowance, numericalBranchProbeAllowance())
        if (work <= 0L) return null
        val stop = params.cancellation or ExecutionControl { lpWorkAllowanceSpent() }
        val report = sink.lp.certificationObserver(LpRoute.NODE)
        return propagator.numericalDirectionalBounds(
            model, column, split, work, directions, stop, retainDeductions,
        ) { metrics ->
            noteNodeOverhead(metrics.work)
            report.observePhase(LpPhaseMetrics(LpSolvePhase.NODE_DEDUCTION, "NUMERICAL_BRANCH_BOUND", 0L,
                work = metrics.work, steps = metrics.completed))
            observe(metrics)
        }
    }

    internal fun noteRootOverhead(ops: Long) {
        chargeWork(ops)
        sink.lp.observeOverhead(ops)
    }

    // Node-LP work the simplex does not meter (assembly, solver setup, exact certification, fixing, bound
    // edits) counts like solve work, so the effort governor sees what an LP node costs.
    internal fun noteNodeOverhead(ops: Long) {
        if (ops <= 0L) return
        totalOverheadOps = saturatedAdd(totalOverheadOps, ops)
        noteSolveOps(ops)
        sink.lp.observeOverhead(ops)
    }

    // Bounds the root harvest by work so the cuts a search inherits do not depend on machine speed.
    internal fun workSpentExceeds(budgetOps: Long, additionalWork: Long = 0L): Boolean =
        budgetOps > 0L && totalSolveOps >= budgetOps - minOf(budgetOps, additionalWork)

    internal fun observeNodeWork(
        reachedOptimum: Boolean,
        degenerateColumns: Int,
        columns: Int,
        rows: Int,
        nonzeros: Long = 0L,
    ) {
        if (!adaptiveWork) return
        lpWorkBudget.observe(reachedOptimum, degenerateColumns, columns, sizeBudget(columns, rows, nonzeros))
    }

    internal fun observeNodeWorkStop(solver: LpSolver) {
        if ((rootQueryPolicy == LpRootQueryPolicy.SHARED_WORK ||
                rootQueryPolicy == LpRootQueryPolicy.INTERRUPTED_WORK) && adaptiveWork &&
            solver.lastTermination == LpFloatTermination.WORK && solver.lastPivots > 0
        ) {
            lpWorkBudget.observeWorkStop()
            nodeWorkStoppedAfterProgress = true
        }
    }

    internal fun observeNodePause() {
        if ((retainedRootEnabled || rootQueryPolicy == LpRootQueryPolicy.CHECKPOINTED_WORK) && adaptiveWork &&
            propagator.floatPaused && propagator.lastMetrics.pivots > 0
        ) lpWorkBudget.observeWorkStop()
    }

    private val ordinarySeparateNodePreparation: Boolean get() = scopedSearch || sparseTrialActive ||
        sparseTrialRequested || requestedPlan.componentOwnership || rootQueryPolicy != LpRootQueryPolicy.SHARED_WORK

    private val separateNodePreparation: Boolean get() =
        (requestedPlan.componentReuse && componentReuseFunded) || ordinarySeparateNodePreparation

    internal val measuresRootQueries: Boolean get() = sparseTrialActive ||
        rootQueryPolicy == LpRootQueryPolicy.INTERRUPTED_WORK ||
        rootQueryPolicy == LpRootQueryPolicy.CHECKPOINTED_WORK
    internal var measuredRootLowerBound: Double? = null
        private set
    internal var rootBoundBeforeSchedulingCuts: Pair<CpToLpRelaxation, Double>? = null

    internal fun recordRootLowerBound(lower: Double) {
        if (measuresRootQueries && lower.isFinite()) {
            measuredRootLowerBound = maxOf(measuredRootLowerBound ?: Double.NEGATIVE_INFINITY, lower)
        }
    }

    internal fun recordOrdinaryRootLowerBound(lower: Double) {
        if (lower.isFinite()) {
            measuredRootLowerBound = maxOf(measuredRootLowerBound ?: Double.NEGATIVE_INFINITY, lower)
        }
    }

    // Expected node solve cost scales linearly in matrix extent (nonzeros + rows + columns), overflow-safe.
    internal fun sizeBudget(columns: Int, rows: Int, nonzeros: Long = 0L): Long {
        if (columns <= 0 || rows <= 0) return MIN_NODE_WORK_OPS
        val extent = saturatedAdd(saturatedAdd(nonzeros.coerceAtLeast(0L), rows.toLong()), columns.toLong())
        val cappedExtent = extent.coerceAtMost(MAX_NODE_WORK_OPS / SIZE_BUDGET_EXTENT_FACTOR)
        return (cappedExtent * SIZE_BUDGET_EXTENT_FACTOR).coerceIn(MIN_NODE_WORK_OPS, MAX_NODE_WORK_OPS)
    }

    // Root and node work share one allowance, so the root cannot consume the whole slice under the looser
    // rootBudgetFraction cap.
    internal fun lpWorkAllowanceSpent(additionalWork: Long = 0L): Boolean =
        lpEffortGovernor.allowanceSpent || lpEffortGovernor.remainingWork()?.let { it <= additionalWork } == true

    private lateinit var lpLadder: LpEffortLadder
    lateinit var lpSeparatorGate: LpSeparatorGate
        private set
    var lpNogoods: LpNogoodPool? = null
        private set
    private val lpBasisByDepth = ArrayList<Basis?>()

    // Set by the search when LP branching is on; the engine only records into it.
    var lpHints: LpHintSink? = null
    var hasComponentHintIncumbent: () -> Boolean = { false }
    val componentGuidanceEvidence = LpComponentGuidanceEvidence()

    internal fun resetComponentFragmentEvidence() {
        componentGuidanceEvidence.reset()
        componentOffers.resetNativeObservation()
        initialComponentOwner = null
        forgetRetainedRoot()
    }

    private var lpBackjump: Learned? = null

    // Cutoff that reduced-cost fixing reads in place of a lower pruning cutoff, so fixings never depend on an
    // optimality gap; NaN fixes against the pruning cutoff.
    internal var fixingCutoff = Double.NaN

    // A lower bound on every point of the last pruned node: positive infinity for a prune that read no
    // objective bound, the pruning cutoff where the arm records nothing tighter.
    internal var lastPruneBound = Double.NaN
        private set

    internal fun recordPruneBound(bound: Double) {
        lastPruneBound = bound
    }

    // A fixed source layout allows bound-only adoption without rebuilding its factorization.
    private var persistentRelaxer: CpToLpRelaxation? = null
    private var persistentRelaxation: LpRelaxation? = null
    private var preparedRootRelaxation: LpRelaxation? = null
    internal var sourceRootBoundLayout: LpRelaxation? = null
        private set
    internal var continuedRootLowerBound: Double? = null
    internal var checkedRootPauseAttempt: Long? = null
    private var layoutPreparation: Iterator<Unit>? = null
    private var layoutPreparationRelaxer: CpToLpRelaxation? = null

    // The fallback node solver stays live for metrics until it is replaced or the engine closes.
    internal var nodeSimplex: PersistentLpSolver? = null
    internal var nodeUsesTrail: Boolean = false

    internal val cpAdapter = CpLpAdapter(this)
    internal val propagator = LpPropagator(
        cpAdapter,
        onEdit = { noteNodeOverhead(it * LpNodeOverhead.EDIT) },
        emptyScopeCharge = ::emptyScopeCharge,
        onOwnerReleased = ::forgetRetainedRoot,
        effort = {
            LpEffortProfile(
                iterations = 0,
                work = nodePreparationWorkBudget(),
                trackDegeneracy = adaptiveWork,
                pricing = pricingOptions,
                componentSplit = params.lpPlan.componentOwnership || automaticComponentReuse,
                componentAdmission = if (automaticComponentReuse && !params.lpPlan.componentOwnership)
                    numericalComponentAdmission else null,
                monolithicPreparationWork = if (automaticComponentReuse && !params.lpPlan.componentOwnership)
                    ordinaryNodePreparationWorkBudget() else null,
            )
        },
        solveContext = solveContext,
        cancellation = params.cancellation,
        queryWorkAllowance = {
            nodeQueryWorkBudget() ?: nodeWorkBudget().takeIf { separateNodePreparation }
        },
        onPreparation = if (separateNodePreparation) ::observeNodePreparation else null,
        structuralPreparationAllowance = if (scopedSearch) ::scopedNodeAllowance else null,
        continuationAllowance = {
            if (sparseRootWork) retainedRootCumulativeWork() else
                lpEffortGovernor.remainingWork()?.takeIf { rootQueryPolicy == LpRootQueryPolicy.CHECKPOINTED_WORK }
        },
    )

    private fun observeNodePreparation(metrics: LpSolveMetrics) {
        sink.lp.observeEngineCost(LpRoute.NODE, metrics)
        noteSolveOps(metrics.workOps)
    }

    internal fun nodeRelaxation(
        relaxer: CpToLpRelaxation,
        session: PropagationSession,
        selectedCuts: List<Cut>? = null,
    ): LpRelaxation? {
        val base = buildNodeRelaxation(relaxer, session) ?: return null
        val relaxation = cpAdapter.cutRelaxation(base, session, selectedCuts) ?: return null
        relaxation.sourceMap?.let(cutPool::remap)
        return relaxation
    }

    private fun buildNodeRelaxation(relaxer: CpToLpRelaxation, session: PropagationSession): LpRelaxation? {
        if (!preparePersistentLayout(relaxer, params.cancellation)) return null
        preparedRootRelaxation = null
        persistentRelaxation?.let {
            return cpAdapter.relaxation(it, session)?.also { rebound ->
                noteNodeOverhead(rebound.model.numVars.toLong() * LpNodeOverhead.EDIT)
            }
        }
        return cpAdapter.relaxation(relaxer, session)
    }

    internal fun sourceRootRelaxation(
        relaxer: CpToLpRelaxation,
        selectedCuts: List<Cut>,
        cancellation: ExecutionControl,
    ): LpRelaxation? {
        if (!preparePersistentLayout(relaxer, cancellation)) return null
        val fixed = persistentRelaxation
        val prepared = preparedRootRelaxation?.takeIf(cpAdapter::isSourceRoot)
        preparedRootRelaxation = null
        val base = prepared ?: if (fixed != null) cpAdapter.sourceRootRelaxation(fixed, cancellation)
        else cpAdapter.sourceRootRelaxation(relaxer, cancellation)
        return base?.let { cpAdapter.sourceRootCuts(it, selectedCuts, cancellation) }
            ?.also {
                if (sparseTrialActive) sourceRootBoundLayout = it
                it.sourceMap?.let(cutPool::remap)
            }
    }

    internal fun discardRootLayoutPreparation() {
        admittedSourceLayout = null
        layoutPreparation = null
        layoutPreparationRelaxer = null
    }

    internal fun prepareRootLayout(lifetime: ExecutionControl, pause: ExecutionControl): Boolean {
        check(!closed) { "LP engine is closed" }
        val relaxer = lpRelaxer ?: return true
        if ((!retainedRootEnabled && !scopedSearch) || !relaxer.persistentLayoutCandidate) return true
        if (persistentRelaxer === relaxer) return !pause()
        val timer = LpPhaseTimer(sink.lp.certificationObserver(LpRoute.ROOT), LpSolvePhase.ROOT_LAYOUT_PREPARATION)
        val before = totalSolveWork()
        var outcome = "PAUSED"
        return try {
            if (layoutPreparationRelaxer !== relaxer) startRootLayoutPreparation(relaxer, lifetime)
            val pending = checkNotNull(layoutPreparation)
            while (!pause() && pending.hasNext()) pending.next()
            if (persistentRelaxer === relaxer) {
                discardRootLayoutPreparation()
                outcome = when {
                    preparedRootRelaxation != null -> "READY"
                    persistentRelaxation != null -> "STATE_DECLINED"
                    else -> "DECLINED"
                }
                !pause()
            } else false
        } catch (_: LpAssemblyCancelled) {
            discardRootLayoutPreparation()
            if (scopedSearch && lifetime()) return false
            persistentRelaxer = relaxer
            persistentRelaxation = null
            preparedRootRelaxation = null
            outcome = "CANCELLED"
            true
        } catch (_: CheckedLongOverflowException) {
            discardRootLayoutPreparation()
            persistentRelaxer = relaxer
            persistentRelaxation = null
            preparedRootRelaxation = null
            outcome = "SCALAR_WIDTH"
            true
        } finally {
            timer.finish(outcome, totalSolveWork() - before)
        }
    }

    private fun startRootLayoutPreparation(relaxer: CpToLpRelaxation, lifetime: ExecutionControl) {
        val admitted = admittedSourceLayout
        discardRootLayoutPreparation()
        cpAdapter.reset()
        persistentRelaxation = null
        preparedRootRelaxation = null
        // Sparse admission has already charged its completed source construction.
        var charged = admitted?.model?.extent() ?: 0L
        val token = lifetime or ExecutionControl {
            retainedRootCumulativeWork() <= 0L ||
                workSpentExceeds(params.lpPlan.rootMaxWork, sink.lp.standaloneWork) ||
                lpWorkAllowanceSpent(sink.lp.standaloneWork)
        }
        layoutPreparationRelaxer = relaxer
        val complete: (LpRelaxation) -> Unit = { base ->
            noteNodeOverhead((base.model.extent() - charged).coerceAtLeast(0L) * LpNodeOverhead.BUILD)
            if (!token() && base.persistentEligible) {
                persistentRelaxation = base
                if (!scopedSearch) {
                    preparedRootRelaxation = cpAdapter.sourceRootRelaxation(base, token)
                    if (sparseTrialActive) sourceRootBoundLayout = preparedRootRelaxation
                    if (preparedRootRelaxation == null) cpAdapter.reset() else prepareRootNumericalOwner(token)
                }
            }
            persistentRelaxer = relaxer
        }
        layoutPreparation = if (admitted != null) {
            sequence<Unit> {
                if (token()) throw LpAssemblyCancelled()
                complete(admitted)
            }.iterator()
        } else {
            relaxer.prepareBuild(RootDomains(problem), token,
                onWork = {
                    charged += it
                    noteNodeOverhead(it * LpNodeOverhead.BUILD)
                },
                onComplete = complete)
        }
    }

    private fun prepareRootNumericalOwner(cancellation: ExecutionControl) {
        val timer = LpPhaseTimer(sink.lp.certificationObserver(LpRoute.ROOT),
            LpSolvePhase.ROOT_NUMERICAL_PREPARATION)
        val before = totalSolveWork()
        var outcome = "DECLINED"
        try {
            if (propagator.prepare(cancellation, retainedRootCumulativeWork())) {
                outcome = "READY"
                preparedRootRelaxation?.let(::retainRootPrimalOwner)
            }
        } finally {
            timer.finish(outcome, totalSolveWork() - before)
        }
    }

    private fun preparePersistentLayout(relaxer: CpToLpRelaxation, cancellation: ExecutionControl): Boolean {
        if (layoutPreparationRelaxer === relaxer && !prepareRootLayout(params.cancellation, cancellation)) return false
        if (persistentRelaxer !== relaxer) {
            val admitted = admittedSourceLayout
            discardRootLayoutPreparation()
            cpAdapter.reset()
            persistentRelaxation = null
            preparedRootRelaxation = null
            if (admitted != null && cancellation()) throw LpAssemblyCancelled()
            val base = admitted ?: relaxer.build(RootDomains(problem), emptyList(), cancellation) {
                noteNodeOverhead(it * LpNodeOverhead.BUILD)
            }
            if (admitted == null) noteNodeOverhead(base.model.extent() * LpNodeOverhead.BUILD)
            if (base.persistentEligible) {
                persistentRelaxation = base
            }
            persistentRelaxer = relaxer
        }
        return true
    }

    internal var lpCounterResults = LpCounterResults()
        private set

    private var leafSolver: LpSolveSession? = null

    // Exact certificates for the gated filter read the retained source rows and live bounds.
    private var gatedResolved = false
    private var gatedFilter: GatedResidual? = null

    @Suppress("TooGenericExceptionCaught") // failed acquisition must restore ownership state for every throwable
    internal fun gatedResidual(session: PropagationSession): GatedResidual? {
        requireOpen()
        if (!params.lpPlan.realResidual) return null
        if (!gatedResolved) {
            gatedResolved = true
            val built = lpRelaxer?.buildGatedResidual(params.cancellation)
            if (built != null && built.gatedRows.isNotEmpty() && built.model.n > 0) {
                val enforced = BooleanArray(built.model.m)
                val simplex = try {
                    newPersistentLpSolver(
                        built.model,
                        params.cancellation,
                        refactorUpdateLimit = GATED_UPDATE_LIMIT,
                        workLimit = lpEffortGovernor.remainingWork()?.coerceAtLeast(1L) ?: 0L,
                        factory = solveContext.engineFactory,
                        pricing = pricingOptions,
                    )
                } catch (failure: Throwable) {
                    gatedResolved = false
                    throw failure
                }
                gatedFilter = GatedResidual(
                    built,
                    simplex,
                    enforced,
                )
            }
        }
        val filter = gatedFilter ?: return null
        filter.relaxation.gatedEnforcement(session, filter.enforced)
        return filter
    }

    fun lastBackjump(): Learned? = lpBackjump

    // Exact residual verdict at a full-assignment leaf. An infeasible leaf pools a theory lemma over the
    // activating literals. FEASIBLE and ATTAINED_OPTIMUM reals complete the assignment exactly;
    // TOLERANCE_OPTIMUM reals are the float optimum toleranceCheck accepted.
    fun leafCertify(
        session: PropagationSession,
        toleranceCheck: ((Sample) -> Boolean)? = null,
    ): LeafRealResult = openLeafCertify(session, toleranceCheck).use { cursor ->
        (cursor.advance() as LpSolveStep.Completed).value
    }

    internal fun openLeafCertify(
        session: PropagationSession,
        toleranceCheck: ((Sample) -> Boolean)? = null,
    ): LpSolveCursor<LeafRealResult> = LpSolveCursor {
        requireOpen()
        lpBackjump = null
        val relaxer = selectedSourceRelaxation ?: lpRelaxer
            ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val relaxation = leafRelaxation(relaxer, session)
            ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val model = relaxation.model
        val solver = leafSolver ?: LpSolveSession(solveContext, pricingOptions, params.lpPlan.componentSplit)
            .also { leafSolver = it }
        val interior = (toleranceCheck as? FiniteSourceAcceptance)?.leafInteriorModel
        var refused = false
        val certified = await(solver.openSolve(
            model,
            cancellation = params.cancellation,
            observer = sink.lp.certificationObserver(LpRoute.STANDALONE),
            counterResults = lpCounterResults,
            floatAccept = toleranceCheck.floatingOptimumAcceptance()?.let { check ->
                { result ->
                    check(leafSample(session, relaxation.floatReals(result.primal, problem))).also { refused = !it }
                }
            },
            floatOffset = relaxation.objectiveConstant.toDouble(),
            claim = LpClaim.ATTAINED_OPTIMUM,
            acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
        ))
        certified.float?.let { sink.lp.observeComponentSplit(it.blocks) }
        when (certified.verdict) {
            LpVerdict.TOLERANCE_OPTIMUM -> LeafRealResult(
                LpVerdict.TOLERANCE_OPTIMUM,
                relaxation.floatReals(checkNotNull(certified.floatOptimum).primal, problem),
            )

            LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.UNBOUNDED -> {
                val sample = leafSample(session, emptyDoubleArray())
                certified.floatUnboundedness?.let { relaxation.toleranceUnboundedLeaf(it, problem, objective, sample) }
                    ?: relaxation.exactLeafResult(certified, problem, objective, sample)
            }

            LpVerdict.INFEASIBLE -> {
                val tolerant = toleranceCheck.openLeafToleranceSolve(
                    { leafSample(session, DoubleArray(problem.numRealVars)) }, params.cancellation, solveContext,
                    pricingOptions, params.lpPlan.componentSplit, sink.lp,
                )
                if (tolerant != null) return@LpSolveCursor await(tolerant)
                // The leaf only rejects; the next restart registers the pooled lemma as a permanent clause.
                val clause = if (certified.floatInfeasibility != null) {
                    certified.floatInfeasibility.takeIf { it.isNotEmpty() }
                        ?.let { LpExplanation.infeasibilityClause(relaxation, it, session) }
                } else {
                    certified.farkasRay
                        ?.let { LpExplanation.infeasibilityClause(relaxation, it, session) }
                        ?: certified.infeasibleRows?.let { LpExplanation.premiseClauseForRows(relaxation, it, session) }
                        ?: activePremiseClause(relaxation, session)
                }
                if (clause != null) lpNogoods?.add(clause)
                LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray(),
                    refutesWithinTolerance = certified.refutesWithinTolerance)
            }

            LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND -> {
                val point = if (refused && interior != null && solveContext.numericalDeductions &&
                    !params.cancellation()
                ) {
                    await(openLeafInteriorPoint(
                        interior, leafSample(session, DoubleArray(problem.numRealVars)), toleranceCheck,
                        params.cancellation, solveContext, pricingOptions, params.lpPlan.componentSplit, sink.lp,
                        onSetupWork = ::noteNodeOverhead,
                    ))
                } else null
                if (point == null) LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
                else LeafRealResult(LpVerdict.FEASIBLE, point, toleranceCompletion = true)
            }
        }.also { it.observeConsumption(sink.lp) }
    }

    // A refusal starts no exact work.
    internal fun openLeafFloatCompletion(
        session: PropagationSession,
        toleranceCheck: (Sample) -> Boolean,
    ): LpSolveCursor<Sample?> = LpSolveCursor {
        requireOpen()
        val check = toleranceCheck.floatingOptimumAcceptance() ?: return@LpSolveCursor null
        val relaxer = selectedSourceRelaxation ?: lpRelaxer ?: return@LpSolveCursor null
        val relaxation = leafRelaxation(relaxer, session) ?: return@LpSolveCursor null
        val model = relaxation.model
        val solver = leafSolver ?: LpSolveSession(solveContext, pricingOptions, params.lpPlan.componentSplit)
            .also { leafSolver = it }
        val float = await(solver.openSolveFloat(
            model,
            params.cancellation,
            sink.lp.certificationObserver(LpRoute.STANDALONE),
            { result -> check(leafSample(session, relaxation.floatReals(result.primal, problem))) },
            relaxation.objectiveConstant.toDouble(),
        )) ?: return@LpSolveCursor null
        sink.lp.observeComponentSplit(float.blocks)
        leafSample(session, relaxation.floatReals(float.primal, problem))
    }

    // An engine that runs no node bounding assembles its layout here, at its first leaf.
    private fun leafRelaxation(relaxer: CpToLpRelaxation, session: PropagationSession): LpRelaxation? = try {
        nodeRelaxation(relaxer, session)
    } catch (_: LpAssemblyCancelled) {
        null
    }

    private fun leafSample(session: PropagationSession, reals: DoubleArray): Sample = Sample(
        BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: false },
        LongArray(problem.numIntVars) { session.intDomain(it).min },
        reals,
    )

    // Weaker than a ray-filtered clause but still a valid lemma; null when some non-global row has no
    // recorded premise.
    private fun activePremiseClause(relaxation: LpRelaxation, session: PropagationSession): IntArray? {
        val lits = IntArrayList()
        val seen = IntHashSet()
        val rows = IntArray(relaxation.model.m) { it }
        val ok = LpExplanation.addRowPremiseLits(lits, seen, relaxation, rows, session)
        return if (ok && lits.size > 0) lits.toIntArray() else null
    }

    fun pruneNode(
        session: PropagationSession,
        effectiveBound: Double,
        objectiveVar: Int,
        objectiveAscending: Boolean,
        deferSimplex: Boolean = false,
    ): Boolean {
        requireOpen()
        if (automaticOrdinaryNodes) sparseRootWork = session.decisionLevel == 0
        lpBackjump = null
        lastPruneBound = effectiveBound
        for (b in bounds) {
            if (deferSimplex && b is LpSimplexBound) continue
            if (b.applicable && b.prune(session, effectiveBound, objectiveVar, objectiveAscending)) return true
        }
        return false
    }

    internal fun linearBoundDominates(session: PropagationSession, cutoff: Double): Boolean {
        if (cutoff.isNaN() || cutoff == Double.POSITIVE_INFINITY) return false
        if (cutoff == Double.NEGATIVE_INFINITY) return true
        if (abs(cutoff) < EXACT_LONG_DOUBLE) {
            val lower = linearLowerBound(objective, session)
            return lower != Long.MIN_VALUE && lower >= cutoff
        }

        return linearBoundDominates(session, checkNotNull(BigFraction.ofDouble(cutoff)))
    }

    internal fun linearBoundDominates(session: PropagationSession, cutoff: BigFraction): Boolean {
        if (session.problem.numBoolVars == 0 && objective.boolWeightValues.isEmpty()) {
            val compact = linearLowerBound(objective, session)
            if (compact != Long.MIN_VALUE) return BigFraction.ofLong(compact) >= cutoff
        }
        var lower = BigFraction.ofLong(objective.constant)
        for (b in 0 until minOf(session.problem.numBoolVars, objective.boolWeightValues.size)) {
            val weight = objective.boolWeightValues[b]
            val value = session.boolValue(b)
            if (value == true || (value == null && weight < 0L)) {
                lower += BigFraction.ofLong(weight)
            }
        }
        val integerTerms = minOf(session.problem.numIntVars, objective.intCoefficientValues.size)
        val activity = linearRowActivity(
            integerTerms, lower, maximum = false,
            coefficient = { objective.intCoefficientValues[it] },
            bound = { index, upper ->
                val domain = session.intDomain(index)
                if (upper) domain.max else domain.min
            },
        ) { total, coefficient, endpoint ->
            total + BigFraction.ofLong(coefficient) * BigFraction.ofLong(endpoint)
        }
        return activity >= cutoff
    }

    private inner class LinearBound(override val applicable: Boolean) : RelaxationBound {

        override fun prune(
            session: PropagationSession,
            effectiveBound: Double,
            objectiveVar: Int,
            objectiveAscending: Boolean,
        ): Boolean {
            if (!effectiveBound.isFinite() || abs(effectiveBound) >= EXACT_LONG_DOUBLE) {
                return linearBoundDominates(session, effectiveBound)
            }
            val lower = linearLowerBound(objective, session)
            if (lower == Long.MIN_VALUE || lower < effectiveBound) return false
            // A Long this small converts exactly; a larger one keeps the cutoff as its recorded bound.
            if (abs(lower.toDouble()) < EXACT_LONG_DOUBLE) lastPruneBound = lower.toDouble()
            return true
        }
    }

    private inner class SchedulingFeasibilityArm(
        private val bound: SchedulingFeasibilityBound,
        private val checkEvery: Int,
    ) : RelaxationBound {
        private var checkCounter = 0
        override val applicable: Boolean get() = true

        override fun prune(
            session: PropagationSession,
            effectiveBound: Double,
            objectiveVar: Int,
            objectiveAscending: Boolean,
        ): Boolean {
            if (++checkCounter % checkEvery != 0 || !bound.isInfeasible(session)) return false
            lastPruneBound = Double.POSITIVE_INFINITY
            sink.scheduling.observeEnergeticPrune()
            lpNogoods?.let { pool -> bound.explain(session)?.let { pool.add(it) } }
            return true
        }
    }

    private inner class LagrangianArm(private val bound: LagrangianDualBound) : RelaxationBound {
        private var multipliers = LongArray(bound.multiplierCount)
        override val applicable: Boolean get() = true

        override fun prune(
            session: PropagationSession,
            effectiveBound: Double,
            objectiveVar: Int,
            objectiveAscending: Boolean,
        ): Boolean {
            val res = bound.computeBound(session, effectiveBound, multipliers, params.lpPlan.lagrangianIterations)
                ?: return false
            multipliers = res.multipliers
            if (res.prune) sink.scheduling.observeLagrangianPrune()
            return res.prune
        }
    }

    private inner class LpSimplexBound : RelaxationBound {
        override val applicable: Boolean get() = lpRelaxer != null

        override fun prune(
            session: PropagationSession,
            effectiveBound: Double,
            objectiveVar: Int,
            objectiveAscending: Boolean,
        ): Boolean {
            val lpRelaxerL = lpRelaxer ?: return false
            if (scopedNodeAllowance() == 0L) return false
            if (lpEffortGovernor.allowanceSpent) return false
            if (rootBoundHandedOff && session.decisionLevel == 0) return false
            if (sparseTrialActive && session.decisionLevel == 0 && retainedRootCumulativeWork() <= 0L) return false
            lpEffortGovernor.observeNode()
            val usesNodeCredit = !params.lpPlan.realResidual && !sparseTrialActive
            if (usesNodeCredit) {
                nodeQueryFunding.observeWork(totalSolveWork())
                nodeQueryFunding.observeNode()
                if (initialRootHasBasis && nodeQueryFunding.available) initialComponentOwner = null
            }
            val rootCredit = fundsComponentOffers(session) && componentCreditApplies()
            if (rootCredit && initialRootOverdrawn) startupQueryFunding.observeNode()
            if (fundsComponentOffers(session) && componentOffers.observeCheck(session, session.work)) {
                sink.lp.observeComponentQueryFundingRestored()
            }
            if (!params.lpPlan.realResidual && (
                    session.decisionLevel > params.lpPlan.boundMaxDepth ||
                        ++lpCheckCounter % params.lpPlan.boundEvery != 0 ||
                        (usesNodeCredit && !nodeQueryFunding.available &&
                            !(rootCredit && componentStartupCreditAvailable())) ||
                        !shouldRunComponentNode(session, effectiveBound) ||
                        !lpLadder.shouldRun()
                    )
            ) {
                return false
            }
            val cutsAllowed = lpLadder.cutsEnabled
            val depth = session.decisionLevel
            // Tightening a child's bounds keeps the parent's optimal basis dual-feasible.
            val warm = if (params.lpPlan.warmStart && depth - 1 in lpBasisByDepth.indices) {
                lpBasisByDepth[depth - 1]
            } else {
                null
            }
            nodeWorkStoppedAfterProgress = false
            nodeWorkFunding = nodeQueryFunding
            chargeUnfinishedRootDebt = false
            chargeLateStartup = false
            nodeQueryStartWork = totalSolveOps
            val outcome = try {
                lpBoundAndFix(
                    lpRelaxerL,
                    session,
                    effectiveBound,
                    sink,
                    objectiveVar = objectiveVar,
                    objectiveAscending = objectiveAscending,
                    cancellation = params.cancellation,
                    hints = lpHints,
                    learn = params.lpPlan.learn,
                    warm = warm,
                    cutsAllowed = cutsAllowed,
                )
            } finally {
                if (usesNodeCredit) {
                    nodeQueryFunding.observeWork(totalSolveWork(), nodeWorkFunding, chargeUnfinishedRootDebt)
                    if (chargeLateStartup) chargeLateStartupWork(workSinceNodeQueryStart())
                }
                chargeLateStartup = false
            }
            if (outcome.queryDeferred) {
                pendingSolveOps = 0L
                return false
            }
            recordInitialNodeConsultation(depth, outcome)
            lpEffortGovernor.observeSolve(pendingSolveOps, outcome.prune,
                nodeWorkStoppedAfterProgress && outcome.basis == null)
            componentNodeCadence.record(automaticNodeComponentOwner(session), effectiveBound, outcome.prune)
            pendingSolveOps = 0L
            if (lpEffortGovernor.isDemoted) sink.lp.observeDemoted()
            if (outcome.basis != null) {
                while (lpBasisByDepth.size <= depth) lpBasisByDepth.add(null)
                lpBasisByDepth[depth] = outcome.basis
            }
            val explanation = outcome.explanation
            if (explanation != null) {
                val analyzed = session.analyzeConflictClause(explanation) as? Learned
                if (analyzed != null && analyzed.asserting) {
                    lpBackjump = analyzed
                } else {
                    lpNogoods?.add(
                        explanation,
                    )
                }
            }
            lpLadder.record(outcome.prune)
            return outcome.prune
        }
    }

    // Short-circuit order: cheap lower bound, scheduling feasibility, Lagrangian bounds, LP relaxation.
    private var bounds: List<RelaxationBound> = emptyList()

    // Drops each hull group whose removal leaves the root LP optimum unchanged, then rebuilds the relaxer
    // once. Per-factor hulls go by group (Element properties sharing an index together); driver-emitted
    init {
        if (!deferred) preparation().forEach { }
    }

    private fun sparseAdmissionQueryWork(config: LpConfig): Long {
        val cumulative = retainedRootCumulativeWork()
        if (!config.permitsAutomaticSparse() || sparseTrialRequested ||
            params.lpPlan.lpWorkBudgetFraction <= 0.0) return cumulative
        val remainingMillis = params.cancellation.deadline()?.let {
            (-it.elapsedNow()).inWholeMilliseconds.coerceAtLeast(0L)
        } ?: return cumulative
        return minOf(cumulative,
            (remainingMillis * params.lpPlan.lpWorkBudgetFraction * LP_WORK_PER_MILLI).toLong().coerceAtLeast(0L))
    }

    private fun observeRootAdmission(admission: LpRootAdmissionObservation) {
        if (!rootPointObservationEnabled) return
        val disposition = when (admission.disposition) {
            LpRootAdmissionDisposition.NOT_CONFIGURED -> LpRootPointDisposition.NOT_CONFIGURED
            LpRootAdmissionDisposition.NOT_CONSIDERED -> LpRootPointDisposition.NOT_CONSIDERED
            LpRootAdmissionDisposition.PROJECTION_SKIPPED -> LpRootPointDisposition.PROJECTION_SKIPPED
            LpRootAdmissionDisposition.ATTEMPTED_DECLINED -> LpRootPointDisposition.ATTEMPTED_DECLINED
            LpRootAdmissionDisposition.ADMITTED -> LpRootPointDisposition.ADMITTED
        }
        observeRootPoint(LpRootPointStage.ADMISSION, disposition, admission = admission)
    }

    internal fun preparation(): Iterator<Unit> = sequence {
        params.lpConfig?.let { config ->
            val admissionCancellation = params.cancellation
            val projectionAllowed = projections?.builtInRelaxation != false
            val preparationWork = retainedRootRemainingWork()
            val queryWork = sparseAdmissionQueryWork(config).let { work ->
                if (scopedSearch) minOf(work, preparationWork) else work
            }
            val plan = with(LpAutoConfig) {
                prepare(problem, config, requestedPlan, objective, admissionCancellation,
                    sparseTrialAllowed = projectionAllowed,
                    sparseTrialWork = preparationWork, sparseTrialQueryWork = queryWork,
                    sourcePreparation = sourcePreparation, allowAutomaticSparse = true,
                    captureSparseAdmission = rootPointObservationEnabled) { admission ->
                    elementIndexes = admission.elementIndexes
                    admission.sparseTrial?.let { trial ->
                        sparseTrialActive = trial.admitted
                        sparseRootWork = trial.admitted
                        automaticOrdinaryNodes = trial.admitted && trial.metrics["Automatic"] == 1L &&
                            admission.withinCeiling
                        if (trial.admitted && trial.metrics["Automatic"] == 1L) {
                            propagator.accountPreparation(::observeNodePreparation)
                        }
                        admittedSourceLayout = trial.sourceLayout.takeIf { trial.admitted }
                        sink.lp.sparseTrial = trial.metrics
                        noteNodeOverhead(trial.work)
                    }
                    admission.observation?.let { observeRootAdmission(it) }
                }
            }
            params = params.copy(lpPlan = plan)
        } ?: run {
            if (rootPointObservationEnabled) {
                observeRootAdmission(LpRootAdmissionObservation(LpRootAdmissionDisposition.NOT_CONFIGURED))
            }
        }
        if (params.lpPlan.bounding && params.lpPlan.componentReuse && !componentReuseFunded &&
            !params.lpPlan.componentOwnership && !sparseTrialActive && !componentFundingDeclineObserved
        ) {
            sink.lp.observeComponentAdmission("FUNDING", 0, 0L)
            componentFundingDeclineObserved = true
        }
        structuralCutSupport = structuralCutSupport || params.lpPlan.circuit
        val schedulingResources = IntArrayList()
        val schedulingCuts = params.lpPlan.schedulingCompletionCuts && params.lpPlan.cuts &&
            !params.lpPlan.realResidual && !problem.intBounds.hasOpenSides
        if (params.lpPlan.cuts && (!structuralCutSupport || schedulingCuts)) {
            for ((index, factor) in problem.factors.withIndex()) {
                if ((factor is AllDifferent && !factor.isAffine) || factor is GlobalCardinality ||
                    factor is PseudoBoolean) {
                    structuralCutSupport = true
                    if (!schedulingCuts) break
                }
                if (schedulingCuts && factor is Cumulative && factor.starts.size >= 2 &&
                    projections?.usesBuiltInRelaxation(index) != false
                ) {
                    schedulingResources.add(index)
                    structuralCutSupport = true
                }
                if ((index + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            }
        }
        lpRelaxer = buildRelaxer(params.lpPlan, deferred = true)
        yield(Unit)
        lpRelaxer?.preparation()?.forEach { yield(Unit) }
        lpSeparators = if (params.lpPlan.cuts || params.lpPlan.circuit) {
            buildList {
                if (params.lpPlan.cuts) {
                    if (schedulingResources.size > 0) {
                        add(SchedulingCompletionSeparator(schedulingResources.toIntArray()))
                    }
                    add(AllDifferentSeparator())
                    add(GccSeparator())
                    add(KnapsackCoverSeparator())
                    add(CliqueCutSeparator())
                    add(AggregationMirSeparator())
                    if (params.lpPlan.impliedBoundCuts) add(ImpliedBoundSeparator())
                    if (params.lpPlan.flowCoverCuts) add(FlowCoverSeparator())
                    val coef = constructionLongArray(problem.numIntVars) {
                        objective.intCoefficientValues.getOrElse(it) { 0L }
                    }
                    add(AssignmentObjectiveCut(coef))
                }
                if (params.lpPlan.circuit) add(CircuitSeparator())
            }
        } else {
            emptyList()
        }
        lpLadder = LpEffortLadder(
            top = LpEffort.ceiling(cutsPermitted = params.lpPlan.cuts),
            reprobeBase = if (params.lpPlan.autoOffReprobe) LpEffortLadder.DEFAULT_REPROBE_BASE else Int.MAX_VALUE,
        )
        lpSeparatorGate = LpSeparatorGate(
            count = lpSeparators.size,
            reprobeBase = if (params.lpPlan.autoOffReprobe) LpEffortLadder.DEFAULT_REPROBE_BASE else Int.MAX_VALUE,
        )
        lpNogoods = if (params.lpPlan.learn) LpNogoodPool() else null
        yield(Unit)
        objective.singleIntObjective()?.takeIf { it.ascending }?.let { single ->
            val owner = StripEnergyMakespanBound(problem, single.varId, deferred = true)
            owner.preparation().forEach { yield(Unit) }
            stripEnergyBound = owner.takeIf { it.applicable }
        }
        if (params.lpPlan.lagrangian) {
            val owner = LagrangianBound(problem, objective, deferred = true)
            owner.preparation().forEach { yield(Unit) }
            lagBound = owner.takeIf { it.applicable }
        }
        if (params.lpPlan.energeticReasoning) {
            val factors = ArrayList<Cumulative>()
            for (fid in problem.factors.indices) {
                val factor = problem.factors[fid]
                if (factor is Cumulative) factors.add(factor)
                if ((fid + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            }
            energeticBound = CumulativeEnergeticBound(problem, factors).takeIf { it.applicable }
        }
        if (params.lpPlan.cumulativeFlow) {
            val views = prepareSchedulingViews(problem)
            val bounded = ArrayList<com.eignex.klause.lp.relaxation.SchedulingView>()
            for (i in views.indices) {
                if (views[i].starts.size in 2..CumulativeFlowBound.MAX_TASKS) bounded.add(views[i])
                if ((i + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            }
            cumulativeFlowBound = CumulativeFlowBound(problem, bounded).takeIf { it.applicable }
        }
        var linearApplicable = true
        for (v in objective.realCoefficientValues.indices) {
            if (objective.realCoefficientValues[v] != 0.0) {
                linearApplicable = false
                break
            }
            if ((v + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
        }
        bounds = listOfNotNull(
            LinearBound(linearApplicable),
            energeticBound?.let { SchedulingFeasibilityArm(it, params.lpPlan.energeticEvery) },
            cumulativeFlowBound?.let { SchedulingFeasibilityArm(it, params.lpPlan.cumulativeFlowEvery) },
            lagBound?.let { LagrangianArm(it) },
            LpSimplexBound(),
        )
    }.iterator()
}

// Eta-chain length before the gated-residual simplex refactorizes. Its pivots accumulate across nodes, so
// the chain must span many re-solves for the kept factorization to pay; each eta costs one extra sparse
// pass per FTRAN/BTRAN.
private const val GATED_UPDATE_LIMIT = 400

// A floor rather than an off switch: with a persistent basis a stopped solve is progress the next node
// resumes from, and it still bounds.
private const val MIN_NODE_WORK_OPS = 10_000L

// Keeps a runaway model from spending without limit.
private const val MAX_NODE_WORK_OPS = 100_000_000L

private const val INITIAL_NODE_WORK_OPS = 1_000_000L

private const val SIZE_BUDGET_EXTENT_FACTOR = 64L

// LP work (simplex plus charged node-LP overhead) done in about one millisecond of LP time.
private const val LP_WORK_PER_MILLI = 20_000L

private fun lpWorkAllowance(budgetMillis: Long?, fraction: Double): Long {
    if (budgetMillis == null || budgetMillis <= 0L || fraction <= 0.0) return 0L
    // Double-to-Long conversion saturates, so a huge budget caps at Long.MAX_VALUE instead of wrapping.
    return (budgetMillis * fraction * LP_WORK_PER_MILLI).toLong().coerceAtLeast(1L)
}

// Work operations per unit of size for node-LP costs the simplex does not meter. Exact certification runs on
// rationals, hence its weight.
internal object LpNodeOverhead {
    const val BUILD = 4L
    const val SETUP = 2L
    const val EXACT = 32L
    const val FIXING = 2L
    const val EDIT = 1L
    const val GUIDANCE = 1L
}

internal fun LpModel.nonzeros(): Long = (doubleView?.colVal?.size ?: csc.rowIdx.size).toLong()

// Rows, columns and nonzeros: the size every whole-model pass is linear in.
internal fun LpModel.extent(): Long = saturatedAdd(saturatedAdd(n.toLong(), m.toLong()), nonzeros())
