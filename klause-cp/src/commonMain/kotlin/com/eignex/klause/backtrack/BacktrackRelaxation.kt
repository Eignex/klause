package com.eignex.klause.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bound.StripEnergyFloor
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.ConflictAnalyzer.AnalysisResult.LearnedConstraint
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.SingleIntObjective
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SharedRootLpPoint
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Opaque runtime handle bound by a relaxation module to a [BacktrackRelaxationConfig]. */
class BacktrackRelaxationHandle @InternalKlauseApi constructor(
    @InternalKlauseApi val provider: BacktrackRelaxationProvider,
)

/**
 * Optional relaxation configuration carried by [BacktrackParams]. Relaxation modules
 * (such as LP bounding and cut exchange) implement this contract without adding dependencies
 * to backtracking itself.
 */
interface BacktrackRelaxationConfig {
    /** Whether this configuration enables any non-default numerical relaxation or cut settings. */
    val isActive: Boolean

    /** Whether this configuration exchanges external state such as global cuts across workers. */
    val exchangesExternalState: Boolean

    /** Whether native cumulative unary-subset propagation may run alongside this relaxation. */
    val permitsCumulativeUnarySubsets: Boolean

    /** Return an equivalent configuration with external state sharing disabled, or `null` if none remains. */
    fun withoutExternalState(): BacktrackRelaxationConfig?

    /** Short human-readable summary for [BacktrackSolver.describe]. */
    fun describe(): String

    /** Runtime relaxation provider bound to this configuration when the solver carries none of its own. */
    fun runtimeHandle(): BacktrackRelaxationHandle
}

@InternalKlauseApi
class RelaxationNogood(val literals: IntArray, val registered: Boolean)

@InternalKlauseApi
interface BacktrackSearchResource : AutoCloseable {
    fun releasePersistentSolvers()

    fun totalSolveWork(): Long
}

@InternalKlauseApi
sealed interface BacktrackPruneResult {
    @InternalKlauseApi
    data object Expanded : BacktrackPruneResult

    @InternalKlauseApi
    class Pruned(
        val backjump: LearnedConstraint? = null,
        val bound: Double = Double.POSITIVE_INFINITY,
        val onBackjump: () -> Unit = {},
    ) : BacktrackPruneResult
}

@InternalKlauseApi
interface BacktrackFeasibilityRelaxation : BacktrackSearchResource {
    val component: SearchComponent
    val preparesRoot: Boolean

    fun prepareRoot(): Boolean

    fun pruneNode(session: PropagationSession): BacktrackPruneResult

    fun drainNogoods(): List<RelaxationNogood>

    fun discardNogoods()

    fun resetQuery()

    fun updateSink(sink: SolveStatsSink?)
}

@InternalKlauseApi
sealed interface BacktrackLeafOutcome {
    @InternalKlauseApi
    data object Infeasible : BacktrackLeafOutcome

    @InternalKlauseApi
    class Indeterminate(
        val uncertifiedReals: DoubleArray? = null,
        val unattainedInfimum: BigFraction? = null,
        val label: String = "INDETERMINATE",
    ) : BacktrackLeafOutcome

    @InternalKlauseApi
    class Unbounded(
        val reals: DoubleArray,
        val exactReals: List<BigFraction>?,
        val direction: List<BigFraction>,
    ) : BacktrackLeafOutcome

    @InternalKlauseApi
    class Completed(
        val reals: DoubleArray,
        val exactReals: List<BigFraction>?,
        val optimal: Boolean,
        val uncertifiedReals: DoubleArray? = null,
        val unattainedInfimum: BigFraction? = null,
    ) : BacktrackLeafOutcome
}

@InternalKlauseApi
interface BacktrackRealLeaf {
    val work: Long
    val resourceStop: TerminationReason?
    val pending: Boolean
    val optimizationPending: Boolean

    fun complete(sample: Sample, cancellation: ExecutionControl, workLimit: Long = 0L): BacktrackLeafOutcome

    fun search(sample: Sample): BacktrackLeafOutcome?

    fun stoppedAt(outcome: BacktrackLeafOutcome): Boolean

    fun finishLeaf()

    fun abandon()

    fun forgetStops()

    fun releaseSolvers()
}

@InternalKlauseApi
object NoOpBacktrackRealLeaf : BacktrackRealLeaf {
    override val work: Long get() = 0L
    override val resourceStop: TerminationReason? get() = null
    override val pending: Boolean get() = false
    override val optimizationPending: Boolean get() = false

    override fun complete(sample: Sample, cancellation: ExecutionControl, workLimit: Long): BacktrackLeafOutcome =
        BacktrackLeafOutcome.Indeterminate()

    override fun search(sample: Sample): BacktrackLeafOutcome = BacktrackLeafOutcome.Indeterminate()

    override fun stoppedAt(outcome: BacktrackLeafOutcome): Boolean = false

    override fun finishLeaf() = Unit

    override fun abandon() = Unit

    override fun forgetStops() = Unit

    override fun releaseSolvers() = Unit
}

@InternalKlauseApi
interface BacktrackRootHost {
    val session: PropagationSession
    val singleObjective: SingleIntObjective?
    val decisionLimit: Long
    val provedRootBound: Double

    fun noteProvedRootBound(bound: Double)

    fun acceptPrimalProposal(
        proposal: Sample,
        token: ExecutionControl,
        onDecline: (String) -> Unit,
    ): MinimizeResult.WithSample?

    fun pooledInitial(): Sample?

    fun solveCancelled(): Boolean

    fun linearDomainLowerBound(): Double?
}

@InternalKlauseApi
class BacktrackRootPrimalResult(
    val incumbent: MinimizeResult.WithSample? = null,
    val roundingPending: Boolean = false,
    // The root relaxation admits no point, so the run is exhausted.
    val refuted: Boolean = false,
)

@InternalKlauseApi
class BacktrackNodePruneRequest(
    val session: PropagationSession,
    val decisionLevel: Int,
    val lpBound: Double,
    val effectiveBound: Double,
    val gapCutoff: Boolean,
    val singleObjVarId: Int,
    val singleObjAscending: Boolean,
    val onPrimalProposal: ((Sample) -> MinimizeResult.WithSample?)? = null,
)

@InternalKlauseApi
interface BacktrackRootRelaxation {
    val effectiveWorkLimit: Long
    val roundingQueryPaused: Boolean

    fun prepareLayout(stop: ExecutionControl, pause: ExecutionControl): Boolean

    fun discardLayout()

    fun runPreparation(host: BacktrackRootHost)

    fun runPrimal(host: BacktrackRootHost): BacktrackRootPrimalResult
}

@InternalKlauseApi
interface BacktrackOptimizationRelaxation : BacktrackSearchResource {
    val isBoundingEnabled: Boolean
    val branching: BacktrackBranching
    val primalPropagationWork: Long
    val root: BacktrackRootRelaxation
    var heldObjectiveCutoff: Double
    var hasIncumbentSupplier: () -> Boolean

    fun preparation(): Iterator<Unit>

    fun attachPropagator(session: PropagationSession): SearchComponent?

    fun chargedDecisionReceipt(cancellation: ExecutionControl): ((SearchDecision) -> Unit)?

    fun stripEnergyFloor(
        session: PropagationSession,
        cancellation: ExecutionControl,
        charge: (Long) -> Unit,
    ): StripEnergyFloor?

    fun pruneNode(request: BacktrackNodePruneRequest): BacktrackPruneResult

    fun drainNogoods(): List<RelaxationNogood>

    fun discardNogoods()

    fun exchangeCuts()

    fun beginRebind()

    fun finishRebind()
}

@InternalKlauseApi
class BacktrackCompletionRequest(
    val problem: Problem,
    val cp: CpSearchComponent,
    val params: BacktrackParams,
    val sink: SolveStatsSink?,
    val cancellation: ExecutionControl,
    val slice: TraversalSlice?,
)

@InternalKlauseApi
class BacktrackFeasibilityRequest(
    val problem: Problem,
    val cp: CpSearchComponent,
    val params: BacktrackParams,
    val sink: SolveStatsSink?,
)

@InternalKlauseApi
class BacktrackLeafRequest(
    val problem: BakedProblem,
    val objective: LinearObjective,
    val params: BacktrackParams,
    val sink: SolveStatsSink,
    val resources: SearchInvocationResources,
    val slice: SliceBudget,
    val pausable: Boolean,
    val sliceExpired: () -> Boolean,
    val runEndToken: () -> ExecutionControl,
    val toleranceCheck: () -> ((Sample) -> Boolean)?,
)

@InternalKlauseApi
class BacktrackOptimizationRequest(
    val problem: BakedProblem,
    val objective: LinearObjective,
    val params: BacktrackParams,
    val pureContinuousLeaf: Boolean,
    val pausable: Boolean,
    val scopedSearch: Boolean,
    val sink: SolveStatsSink,
    val tuning: BacktrackTuning,
    val sharedRootLpPoint: SharedRootLpPoint?,
    val nodeWorkAllowance: () -> Long?,
    val rootWorkAllowance: () -> Long?,
)

@InternalKlauseApi
interface BacktrackRelaxationProvider {
    fun openCompletion(request: BacktrackCompletionRequest): BacktrackCompletion

    fun openFeasibility(request: BacktrackFeasibilityRequest): BacktrackFeasibilityRelaxation?

    fun openRealLeaf(request: BacktrackLeafRequest): BacktrackRealLeaf

    fun openOptimization(request: BacktrackOptimizationRequest): BacktrackOptimizationRelaxation

    fun standaloneWork(sink: SolveStatsSink?): Long
}
