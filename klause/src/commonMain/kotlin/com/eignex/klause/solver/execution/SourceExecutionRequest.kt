package com.eignex.klause.solver.execution

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.neighborhood.JointRepairObservation
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.util.ExecutionControl

// Diagnostic observers of one finite portfolio, each absent unless a caller attached it.
internal data class PortfolioObservers(
    val onLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
    val onGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
    val onJointRepair: ((String, Long, JointRepairObservation) -> Unit)? = null,
    val onSession: ((String, PropagationSession) -> Unit)? = null,
    val onRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
)

/** Typed execution controls for one already captured source invocation. */
class SourceExecutionRequest private constructor(
    /** Source and operation selected once by setup. */
    val invocation: PreparedSourceInvocation,
    /** Existing finite controls, constructed only when finite execution is selected. */
    val finiteRequest: ((FiniteSolveShape) -> FiniteSolveRequest)?,
    /** Native linear and heuristic controls, retaining their existing work currencies. */
    val theory: TheoryParams,
    /** Native polynomial and finite-composition controls. */
    val polynomial: PolynomialTheoryParams,
    /** Requested arithmetic portfolio lanes. */
    val cores: Int,
    /** Optional override of canonical source preparation. */
    val presolveConfig: PresolveConfig?,
    /** Containing token for the optional source preparation phase. */
    val presolveCancellation: ExecutionControl,
    /** Shared source preparation ledger, without a renewed allowance. */
    val presolveBudget: PresolveBudget?,
    /** Optional native integer controls, retaining their shared decision allowance. */
    val nonlinearInteger: NonlinearIntegerTheoryParams?,
    /** Optional full native function controls, including representation and depth limits. */
    val transcendental: TranscendentalTheoryParams?,
    /** Containing decision and heuristic allowance when resolved through common execution options. */
    val nodeBudget: NodeBudget?,
    /** Caller policy retained independently of immutable source declarations. */
    val policy: SourceExecutionPolicy = SourceExecutionPolicy(explicitPresolve = presolveConfig != null),
    /** Whether the selected preparation phase returns diagnostics without constructing search workers. */
    val prepareOnly: Boolean = false,
    internal val observers: PortfolioObservers = PortfolioObservers(),
    internal val tuning: EngineTuning = EngineTuning.DEFAULT,
) {
    internal fun withPortfolioRootPointObserver(
        observer: (String, LpRootPointObservation) -> Unit,
    ): SourceExecutionRequest {
        require(invocation.request.engine == FiniteEngine.MIXED &&
            invocation.executionKind == SourceExecutionKind.FINITE && !prepareOnly) {
            "root point observation requires mixed finite source execution"
        }
        return withObservers(observers.copy(onRootPoint = observer))
    }

    internal fun withPortfolioLpQueryObserver(
        observer: (String, Double?, LpQueryObservation) -> Unit,
    ): SourceExecutionRequest {
        require(invocation.request.engine == FiniteEngine.MIXED &&
            invocation.executionKind == SourceExecutionKind.FINITE && !prepareOnly) {
            "LP query observation requires mixed finite source execution"
        }
        return withObservers(observers.copy(onLpQuery = observer))
    }

    internal fun withPortfolioGuidanceObserver(
        observer: (String, PooledGuidanceObservation) -> Unit,
    ): SourceExecutionRequest {
        require(invocation.request.engine == FiniteEngine.MIXED &&
            invocation.executionKind == SourceExecutionKind.FINITE && !prepareOnly) {
            "guidance observation requires mixed finite source execution"
        }
        return withObservers(observers.copy(onGuidance = observer))
    }

    internal fun withPortfolioJointRepairObserver(
        observer: (String, Long, JointRepairObservation) -> Unit,
    ): SourceExecutionRequest {
        require(invocation.request.engine == FiniteEngine.MIXED &&
            invocation.executionKind == SourceExecutionKind.FINITE && !prepareOnly) {
            "joint repair observation requires mixed finite source execution"
        }
        return withObservers(observers.copy(onJointRepair = observer))
    }

    internal fun withPortfolioSessionObserver(
        observer: (String, PropagationSession) -> Unit,
    ): SourceExecutionRequest {
        require(cores == 1 && invocation.request.engine in setOf(FiniteEngine.BACKTRACK, FiniteEngine.MIXED) &&
            invocation.executionKind == SourceExecutionKind.FINITE && !prepareOnly) {
            "native session observation requires single-core finite portfolio execution"
        }
        return withObservers(observers.copy(onSession = observer))
    }

    private fun withObservers(observers: PortfolioObservers): SourceExecutionRequest =
        SourceExecutionRequest(invocation, finiteRequest, theory, polynomial, cores, presolveConfig,
            presolveCancellation, presolveBudget, nonlinearInteger, transcendental, nodeBudget, policy,
            prepareOnly, observers, tuning)

    internal fun withValidationCancellation(stop: ExecutionControl): SourceExecutionRequest {
        val boundedPolynomial = polynomial.copy(cancellation = polynomial.cancellation or stop)
        return SourceExecutionRequest(invocation, finiteRequest,
            theory.copy(cancellation = theory.cancellation or stop), boundedPolynomial,
            cores, presolveConfig, presolveCancellation, presolveBudget,
            nonlinearInteger?.let {
                it.copy(polynomial = it.polynomial.copy(cancellation = it.polynomial.cancellation or stop))
            },
            transcendental?.let { it.copy(cancellation = it.cancellation or stop) }, nodeBudget, policy,
            prepareOnly, observers, tuning)
    }

    /**
     * Resolve common options once for the captured route. Omitted native limits use their parameter
     * types' defaults. The finite factory supplies optional application hooks and policy defaults.
     */
    constructor(
        invocation: PreparedSourceInvocation,
        executionOptions: ExecutionOptions,
        finiteRequest: ((FiniteSolveShape) -> FiniteSolveRequest)? = null,
        cores: Int = 1,
        randomSeed: Long? = null,
        nodeBudget: NodeBudget? = null,
        timeout: ExecutionControl = ExecutionControl.Never,
        cancellation: ExecutionControl = ExecutionControl.Never,
        presolveConfig: PresolveConfig? = null,
        presolveCancellation: ExecutionControl = ExecutionControl.Never,
        presolveBudget: PresolveBudget? = null,
    ) : this(
        invocation, SourceExecutionPolicy(explicitPresolve = presolveConfig != null), executionOptions,
        finiteRequest, cores, randomSeed, nodeBudget, timeout, cancellation, presolveConfig,
        presolveCancellation, presolveBudget,
    )

    /** Resolve caller policy and common options for the captured source before constructing workers. */
    constructor(
        invocation: PreparedSourceInvocation,
        policy: SourceExecutionPolicy,
        executionOptions: ExecutionOptions = ExecutionOptions(),
        finiteRequest: ((FiniteSolveShape) -> FiniteSolveRequest)? = null,
        cores: Int = 1,
        randomSeed: Long? = null,
        nodeBudget: NodeBudget? = null,
        timeout: ExecutionControl = ExecutionControl.Never,
        cancellation: ExecutionControl = ExecutionControl.Never,
        presolveConfig: PresolveConfig? = null,
        presolveCancellation: ExecutionControl = ExecutionControl.Never,
        presolveBudget: PresolveBudget? = null,
    ) : this(
        invocation,
        bindSourceExecutionControls(
            invocation, executionOptions, finiteRequest, randomSeed, nodeBudget, cores, timeout, cancellation,
            presolveConfig, presolveCancellation, presolveBudget, policy,
        ),
        cores,
        presolveCancellation,
        presolveBudget,
        policy,
    )

    private constructor(
        invocation: PreparedSourceInvocation,
        controls: SourceExecutionControls,
        cores: Int,
        presolveCancellation: ExecutionControl,
        presolveBudget: PresolveBudget?,
        policy: SourceExecutionPolicy,
    ) : this(
        invocation, controls.finiteRequest, controls.theory, controls.polynomial, cores,
        controls.presolveConfig, presolveCancellation, presolveBudget,
        controls.nonlinearInteger, controls.transcendental,
        controls.nodeBudget, policy, controls.prepareOnly, tuning = controls.tuning,
    )

    /** Bind existing finite, linear or polynomial controls to their captured source. */
    constructor(
        invocation: PreparedSourceInvocation,
        finiteRequest: ((FiniteSolveShape) -> FiniteSolveRequest)? = null,
        theory: TheoryParams = TheoryParams(),
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        cores: Int = 1,
        presolveConfig: PresolveConfig? = null,
        presolveCancellation: ExecutionControl = ExecutionControl.Never,
        presolveBudget: PresolveBudget? = null,
    ) : this(
        invocation, finiteRequest, theory, polynomial, cores, presolveConfig,
        presolveCancellation, presolveBudget, null, null, theory.nodeBudget,
    )

    /** Bind full native integer controls without replacing their polynomial or node ledger. */
    constructor(
        invocation: PreparedSourceInvocation,
        nonlinearInteger: NonlinearIntegerTheoryParams,
        cores: Int = 1,
    ) : this(
        invocation, null, TheoryParams(), nonlinearInteger.polynomial, cores, null,
        ExecutionControl.Never, null, nonlinearInteger, null, nonlinearInteger.nodeBudget,
    )

    /** Bind full exact function controls without renewing the containing invocation. */
    constructor(
        invocation: PreparedSourceInvocation,
        transcendental: TranscendentalTheoryParams,
        cores: Int = 1,
    ) : this(
        invocation, null, TheoryParams(), PolynomialTheoryParams(), cores, null,
        ExecutionControl.Never, null, null, transcendental, transcendental.nodeBudget,
    )

    init {
        require(cores > 0)
        if (invocation.request.engine == FiniteEngine.FIXED && cores > 1) {
            throw PipelineConfigException("engine 'fixed' is single-core; use 'backtrack' for a parallel pool")
        }
        policy.validate(invocation.executionKind, invocation.request.engine, prepareOnly = prepareOnly,
            presolveConfig = presolveConfig,
            canonicalPolynomial = invocation.canonicalPolynomial)
    }
}
