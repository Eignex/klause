package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.neighborhood.JointRepairObservation
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenPreparation
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.TranscendentalOptimizationExecution
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.finite.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.finite.FiniteSolveResult
import com.eignex.klause.solver.pipeline.finite.SourceWitnessPublication
import com.eignex.klause.solver.pipeline.finite.requestsFiniteNumericalCompanions
import com.eignex.klause.solver.pipeline.finite.requestsNumericalJointRepair
import com.eignex.klause.solver.pipeline.finite.solve
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.executeNumericalOpenLinear
import com.eignex.klause.solver.pipeline.polynomial.NumericalPolynomialResult
import com.eignex.klause.solver.pipeline.polynomial.afterSourcePreparation
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.pipeline.polynomial.executeNumericalPolynomial
import com.eignex.klause.solver.pipeline.polynomial.optimize
import com.eignex.klause.solver.pipeline.polynomial.prepareSource
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.AttachedSourceFormula
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.NativeSourceExecution
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import kotlin.time.Duration

/** Installed execution family, after source routing and operation admission. */
enum class SourceExecutionKind {
    /** Finite execution with its retained source shape. */
    FINITE,

    /** Complete linear arithmetic with the requested complete or heuristic strategy. */
    LINEAR,

    /** Finite composition with polynomial completion. */
    POLYNOMIAL,

    /** Source-checked witness search without an available complete arithmetic route. */
    HEURISTIC,

    /** Source deductions already established infeasibility. */
    REFUTED,

    /** Exact integer polynomial search with original open coordinates. */
    NONLINEAR_INTEGER,

    /** Exact real functions with their native source and resource diagnostics. */
    FUNCTIONS,
}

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
    internal val onPortfolioLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
    internal val onPortfolioGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
    internal val onPortfolioJointRepair: ((String, Long, JointRepairObservation) -> Unit)? = null,
    internal val onPortfolioSession: ((String, PropagationSession) -> Unit)? = null,
    internal val onPortfolioRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
) {
    internal fun withPortfolioRootPointObserver(
        observer: (String, LpRootPointObservation) -> Unit,
    ): SourceExecutionRequest {
        require(invocation.request.engine == FiniteEngine.MIXED &&
            SourceSetup.executionKind(invocation) == SourceExecutionKind.FINITE && !prepareOnly) {
            "root point observation requires mixed finite source execution"
        }
        return SourceExecutionRequest(invocation, finiteRequest, theory, polynomial, cores, presolveConfig,
            presolveCancellation, presolveBudget, nonlinearInteger, transcendental, nodeBudget, policy,
            prepareOnly, onPortfolioLpQuery, onPortfolioGuidance, onPortfolioJointRepair, onPortfolioSession, observer)
    }

    internal fun withPortfolioLpQueryObserver(
        observer: (String, Double?, LpQueryObservation) -> Unit,
    ): SourceExecutionRequest {
        require(invocation.request.engine == FiniteEngine.MIXED &&
            SourceSetup.executionKind(invocation) == SourceExecutionKind.FINITE && !prepareOnly) {
            "LP query observation requires mixed finite source execution"
        }
        return SourceExecutionRequest(invocation, finiteRequest, theory, polynomial, cores, presolveConfig,
            presolveCancellation, presolveBudget, nonlinearInteger, transcendental, nodeBudget, policy,
            prepareOnly, observer, onPortfolioGuidance, onPortfolioJointRepair, onPortfolioSession,
            onPortfolioRootPoint)
    }

    internal fun withPortfolioGuidanceObserver(
        observer: (String, PooledGuidanceObservation) -> Unit,
    ): SourceExecutionRequest {
        require(invocation.request.engine == FiniteEngine.MIXED &&
            SourceSetup.executionKind(invocation) == SourceExecutionKind.FINITE && !prepareOnly) {
            "guidance observation requires mixed finite source execution"
        }
        return SourceExecutionRequest(invocation, finiteRequest, theory, polynomial, cores, presolveConfig,
            presolveCancellation, presolveBudget, nonlinearInteger, transcendental, nodeBudget, policy,
            prepareOnly, onPortfolioLpQuery, observer, onPortfolioJointRepair, onPortfolioSession,
            onPortfolioRootPoint)
    }

    internal fun withPortfolioJointRepairObserver(
        observer: (String, Long, JointRepairObservation) -> Unit,
    ): SourceExecutionRequest {
        require(invocation.request.engine == FiniteEngine.MIXED &&
            SourceSetup.executionKind(invocation) == SourceExecutionKind.FINITE && !prepareOnly) {
            "joint repair observation requires mixed finite source execution"
        }
        return SourceExecutionRequest(invocation, finiteRequest, theory, polynomial, cores, presolveConfig,
            presolveCancellation, presolveBudget, nonlinearInteger, transcendental, nodeBudget, policy,
            prepareOnly, onPortfolioLpQuery, onPortfolioGuidance, observer, onPortfolioSession,
            onPortfolioRootPoint)
    }

    internal fun withPortfolioSessionObserver(
        observer: (String, PropagationSession) -> Unit,
    ): SourceExecutionRequest {
        require(cores == 1 && invocation.request.engine in setOf(FiniteEngine.BACKTRACK, FiniteEngine.MIXED) &&
            SourceSetup.executionKind(invocation) == SourceExecutionKind.FINITE && !prepareOnly) {
            "native session observation requires single-core finite portfolio execution"
        }
        return SourceExecutionRequest(invocation, finiteRequest, theory, polynomial, cores, presolveConfig,
            presolveCancellation, presolveBudget, nonlinearInteger, transcendental, nodeBudget, policy,
            prepareOnly, onPortfolioLpQuery, onPortfolioGuidance, onPortfolioJointRepair, observer,
            onPortfolioRootPoint)
    }

    internal fun withValidationCancellation(stop: ExecutionControl): SourceExecutionRequest {
        val boundedPolynomial = polynomial.copy(cancellation = polynomial.cancellation or stop)
        return SourceExecutionRequest(invocation, finiteRequest,
            theory.copy(cancellation = theory.cancellation or stop), boundedPolynomial,
            cores, presolveConfig, presolveCancellation, presolveBudget,
            nonlinearInteger?.let {
                it.copy(polynomial = it.polynomial.copy(cancellation = it.polynomial.cancellation or stop))
            },
            transcendental?.let { it.copy(cancellation = it.cancellation or stop) }, nodeBudget, policy,
            prepareOnly, onPortfolioLpQuery, onPortfolioGuidance, onPortfolioJointRepair, onPortfolioSession,
            onPortfolioRootPoint)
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
        controls.nodeBudget, policy, controls.prepareOnly,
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
        policy.validate(SourceSetup.executionKind(invocation), invocation.request.engine, prepareOnly = prepareOnly,
            presolveConfig = presolveConfig,
            canonicalPolynomial = invocation.canonicalPolynomial)
    }
}

/** Streaming publications retain their native source-coordinate and exact-value contracts. */
class SourceExecutionCallbacks(
    /** Finite source samples and portfolio improvements. */
    val finite: FiniteSolveCallbacks = FiniteSolveCallbacks({}, {}),
    /** Checked source improvements with rational objective values. */
    val onLinearIncumbent: ((SourceIncumbentPublication) -> Unit)? = null,
    /** Checked exact polynomial source improvements, including algebraic values. */
    val onQuadraticIncumbent: ((QuadraticIncumbentPublication) -> Unit)? = null,
) {
    private var sourceIncumbent: ((com.eignex.klause.solver.validation.LinearSourceWitness) -> Unit)? = null

    /** Checked original-unit linear point, emitted before its ordinary engine callback. */
    val onLinearSourceIncumbent: ((com.eignex.klause.solver.validation.LinearSourceWitness) -> Unit)?
        get() = sourceIncumbent

    /** Observe original declaration coordinates and source-unit values after source checking. */
    constructor(
        onLinearSourceIncumbent: (com.eignex.klause.solver.validation.LinearSourceWitness) -> Unit,
        finite: FiniteSolveCallbacks = FiniteSolveCallbacks({}, {}),
        onLinearIncumbent: ((SourceIncumbentPublication) -> Unit)? = null,
        onQuadraticIncumbent: ((QuadraticIncumbentPublication) -> Unit)? = null,
    ) : this(finite, onLinearIncumbent, onQuadraticIncumbent) {
        sourceIncumbent = onLinearSourceIncumbent
    }
}

/** Native result of a source operation; adapters retain every producing mechanism's payload. */
sealed class SourceExecutionResult protected constructor(
    /** Original source binding, whose source identity and interpretation remain immutable. */
    val invocation: PreparedSourceInvocation,
    /** Original-unit point acceptance and claim qualification, absent for another source representation. */
    val linearSource: LinearSourceOutcome?,
) : SourceSemanticsOwner {
    protected constructor(invocation: PreparedSourceInvocation) : this(invocation, null)
    override val semantics: EffectiveSourceSemantics = invocation.source.semantics

    /** Source preparation observation, including unchanged and allowance-stopped phases. */
    var preparationStats: PresolveStats? = null
        internal set

    /** Source preparation diagnostics, without a solved witness, bound or terminal. */
    class Prepared internal constructor(
        invocation: PreparedSourceInvocation,
        /** Original model before optional preparation. */
        val originalProblem: Problem,
        /** Prepared model and phase diagnostics. */
        val result: OpenPreparation,
        /** Time spent in the optional preparation phase. */
        val elapsed: Duration,
    ) : SourceExecutionResult(invocation)

    /** Resolved complete-search admission, independent of source witness and terminal qualification. */
    val completeSearchAdmitted: Boolean?
        get() = when (this) {
            is Finite -> result.completeSearchAdmitted
            is Prepared, is Declined, is Refuted -> null
            else -> invocation.admission?.let { admission ->
                ExecutionStrategy.COMPLETE in admission.arms &&
                    SourceSetup.executionKind(invocation) != SourceExecutionKind.HEURISTIC
            }
        }

    /** Finite preparation, native outcome and scoped engine evidence. */
    class Finite internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: FiniteSolveResult,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Linear search or source-checked heuristic result, including values, limits and rays. */
    class Linear internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: OpenTheoryExecution,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Polynomial source satisfaction and native resource telemetry. */
    class Polynomial internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: PolynomialTheoryExecution,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Source optimization with algebraic scores and completion attestations. */
    class Quadratic internal constructor(
        invocation: PreparedSourceInvocation,
        /** Result in the quadratic objective surface. */
        val result: QuadraticOptimizationExecution,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Exact function result with its complete native resource observations. */
    class Transcendental internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: TranscendentalTheoryExecution,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Optimization with exact original-function incumbent checks. */
    class TranscendentalOptimization internal constructor(
        invocation: PreparedSourceInvocation,
        /** Optimization verdict and cumulative native work diagnostics. */
        val result: TranscendentalOptimizationExecution,
    ) : SourceExecutionResult(invocation)

    /** Required preparation declined before a native worker could execute. */
    class Declined internal constructor(
        invocation: PreparedSourceInvocation,
        /** Containing interruption or unsupported source preparation. */
        val reason: TerminationReason,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Source preparation refutation, without fabricating a producing engine's certificate. */
    class Refuted internal constructor(
        invocation: PreparedSourceInvocation,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)
}

/** Inspect the selected execution family without allocating a worker or changing the source plan. */
fun SourceSetup.executionKind(invocation: PreparedSourceInvocation): SourceExecutionKind =
    if (invocation.engineRoute is SourceProblemRoute.OpenTheory && invocation.usesNumericalOpenLinear) {
        SourceExecutionKind.LINEAR
    } else executionKind(invocation.engineRoute, invocation.source)

internal fun SourceSetup.executionKind(route: SourceProblemRoute, source: SourceAttachment): SourceExecutionKind =
    when (route) {
        is SourceProblemRoute.NativeFormula -> when (route.execution) {
            is NativeSourceExecution.IntegerPolynomial -> SourceExecutionKind.NONLINEAR_INTEGER

            is NativeSourceExecution.Functions -> SourceExecutionKind.FUNCTIONS

            is NativeSourceExecution.Polynomial -> SourceExecutionKind.POLYNOMIAL

            null -> when (source.formula) {
                is AttachedSourceFormula.Linear -> SourceExecutionKind.LINEAR
                is AttachedSourceFormula.IntegerPolynomial -> SourceExecutionKind.NONLINEAR_INTEGER
                is AttachedSourceFormula.Functions -> SourceExecutionKind.FUNCTIONS
                is AttachedSourceFormula.Polynomial, null -> SourceExecutionKind.POLYNOMIAL
            }
        }

        is SourceProblemRoute.Finite -> SourceExecutionKind.FINITE

        is SourceProblemRoute.PolynomialTheory -> SourceExecutionKind.POLYNOMIAL

        is SourceProblemRoute.OpenTheory -> if (route.request.objective == null || OpenTheoryPipeline.canMinimize(
                route.request,
            )
        ) {
            SourceExecutionKind.LINEAR
        } else {
            SourceExecutionKind.HEURISTIC
        }

        is SourceProblemRoute.UnsupportedOpen -> SourceExecutionKind.HEURISTIC

        SourceProblemRoute.Refuted -> SourceExecutionKind.REFUTED
    }

/** Execute the captured route and operation while retaining the native result and containing stop. */
fun SourceSetup.execute(
    request: SourceExecutionRequest,
    callbacks: SourceExecutionCallbacks = SourceExecutionCallbacks(),
): SourceExecutionResult {
    val invocation = request.invocation
    val declinedPreparation = (invocation.engineRoute as? SourceProblemRoute.NativeFormula)
        ?.let { it.execution == null && invocation.linearSource?.independentChecks == null } == true
    if (!declinedPreparation && invocation.operation == ExecutionOperation.ENUMERATE &&
        executionKind(invocation) !in setOf(SourceExecutionKind.FINITE, SourceExecutionKind.REFUTED)
    ) return SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
    val kind = validateSourceExecution(request)
    if (request.prepareOnly && kind == SourceExecutionKind.LINEAR) return prepareSourceExecution(request)
    val validation = request.invocation.source.takeIf {
        kind != SourceExecutionKind.FINITE && it.witnessValidators.isNotEmpty()
    }?.let {
        val controls = listOfNotNull(request.invocation.cancellation, request.theory.cancellation,
            request.theory.timeout, request.polynomial.cancellation, request.polynomial.timeout,
            request.transcendental?.cancellation, request.transcendental?.timeout,
            request.nonlinearInteger?.polynomial?.cancellation, request.nonlinearInteger?.polynomial?.timeout)
        val owner = controls.firstOrNull { control -> control.accounting != null } ?: ExecutionControl.Never
        val stop = controls.fold(ExecutionControl.Never.withAccounting(owner)) { joined, control ->
            joined.includingStop(control)
        }
        SourceWitnessPublication(it, stop)
    }
    val auxiliaryLayout = when {
        kind == SourceExecutionKind.FINITE || kind == SourceExecutionKind.REFUTED -> null
        kind == SourceExecutionKind.LINEAR && invocation.engineRoute is SourceProblemRoute.OpenTheory -> null
        invocation.canonicalPolynomial && !invocation.source.semantics.relaxesFeasibility -> null
        else -> (invocation.enginePlan?.factorProjections ?: invocation.linearSource?.independentChecks?.projections)
            ?.independentLayout(invocation.cancellation.includingStop(request.theory.cancellation)
                .includingStop(request.theory.timeout), request.presolveBudget)
    }
    val executionRequest = validation?.let { request.withValidationCancellation(it.stop) } ?: request
    fun executeValidated(
        bound: SourceExecutionRequest,
        observed: SourceExecutionCallbacks,
        bindScope: ((ExecutionControl, Boolean) -> Unit)?,
    ): SourceExecutionResult {
        if (kind == SourceExecutionKind.FUNCTIONS && invocation.operation == ExecutionOperation.OPTIMIZE) {
            return executeCapturedSource(bound, observed, bindScope, validation)
        }
        val result = executeCapturedSource(bound, validation?.callbacks(observed) ?: observed, bindScope)
        return validation?.qualify(result) ?: result
    }
    val result = if (request.invocation.linearSource != null) {
        executeLinearSource(executionRequest, callbacks, ::executeValidated)
    } else executeValidated(executionRequest, callbacks, null)
    if (kind != SourceExecutionKind.FINITE) {
        val observed = result.preparationStats ?: when (result) {
            is SourceExecutionResult.Linear -> when (val execution = result.result) {
                is OpenTheoryExecution.Satisfy -> execution.result.stats.presolve
                is OpenTheoryExecution.Optimize -> execution.result.stats.presolve
            }
            else -> null
        }
        val config = request.presolveConfig ?: PresolveConfig.DEFAULT
        val effort = if (request.presolveBudget == null && observed?.effort != null) {
            observed.effort
        } else config.effortStats(request.presolveBudget, observed?.effort?.elapsed ?: Duration.ZERO)
        val observedSignature = observed?.modelSignature ?: when (val route = invocation.engineRoute) {
            is SourceProblemRoute.OpenTheory -> presolvedModelSignature(
                route.request.model, route.request.minimizedObjective, infeasible = false,
            )
            else -> null
        }
        result.preparationStats = (observed ?: PresolveStats()).copy(
            effort = effort,
            modelSignature = observedSignature,
            components = observed?.components ?: auxiliaryLayout?.stats,
        )
    }
    return result
}

private fun validateSourceExecution(request: SourceExecutionRequest): SourceExecutionKind {
    val invocation = request.invocation
    val kind = SourceSetup.executionKind(invocation)
    if (invocation.operation !in setOf(
            ExecutionOperation.SATISFY,
            ExecutionOperation.OPTIMIZE,
            ExecutionOperation.ENUMERATE,
        )
    ) {
        throw PipelineConfigException("source execution does not support ${invocation.operation} on $kind")
    }
    require(request.nonlinearInteger == null || kind == SourceExecutionKind.NONLINEAR_INTEGER) {
        "native integer controls require their captured integer source"
    }
    require(request.transcendental == null || kind == SourceExecutionKind.FUNCTIONS) {
        "native function controls require their captured function source"
    }
    return kind
}

private fun executeCapturedSource(
    request: SourceExecutionRequest,
    callbacks: SourceExecutionCallbacks,
    bindScope: ((ExecutionControl, Boolean) -> Unit)? = null,
    validation: SourceWitnessPublication? = null,
): SourceExecutionResult {
    val invocation = request.invocation
    val kind = SourceSetup.executionKind(invocation)
    val engine = invocation.request.engine
    val route = invocation.engineRoute
    if (route is SourceProblemRoute.UnsupportedOpen && invocation.readsToleranceSlack) {
        return SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
    }
    return when (route) {
        is SourceProblemRoute.NativeFormula -> executeNativeSource(request, route, callbacks, validation)

        is SourceProblemRoute.Finite -> {
            val shape = invocation.finiteShape()
            val finite = request.finiteRequest?.invoke(shape)
                ?: throw PipelineConfigException("finite source execution requires its typed finite controls")
            require(finite.shape === shape) { "finite execution belongs to a different source invocation" }
            invocation.requireFiniteExecution(finite.shape, finite.engine, finite.operation)
            require(request.onPortfolioRootPoint == null || (finite.cores == 1 && !finite.prepareOnly)) {
                "root point observation requires a single-core finite solve"
            }
            bindScope?.invoke(
                finite.cancellation or ExecutionControl { finite.deadlineExceeded() },
                finite.toleranceCheck == null,
            )
            val result = FinitePipeline.solve(finite, callbacks.finite, finite.lpSolveContext,
                if (invocation.requestsFiniteNumericalCompanions || invocation.requestsNumericalJointRepair) {
                    request.theory.boundTo(invocation)
                } else null,
                request.onPortfolioLpQuery, request.onPortfolioGuidance, request.onPortfolioJointRepair,
                request.onPortfolioSession, request.onPortfolioRootPoint)
            SourceExecutionResult.Finite(invocation, result)
        }

        is SourceProblemRoute.OpenTheory -> {
            val params = request.theory.boundTo(invocation)
            if (invocation.usesNumericalOpenLinear) {
                val result = executeNumericalOpenLinear(invocation, route.request, params, callbacks.onLinearIncumbent)
                return SourceExecutionResult.Linear(invocation, result)
            }
            if (invocation.readsToleranceSlack) return SourceExecutionResult.Declined(invocation,
                TerminationReason.Unsupported)
            // Native workers own the lowered view; the linear source stays with the invocation to qualify claims.
            val native = if (invocation.linearSource == null) route.request else
                route.request.withPreparedPlan(route.preparedPlan.linearWorkingPlan(),
                    requireNotNull(invocation.linearSource).workingGapTolerance())
            val result = if (kind == SourceExecutionKind.HEURISTIC) {
                executeSourceHeuristic(invocation, native.preparedPlan, params, request.cores, callbacks)
            } else {
                val prepared = native.withPresolve(
                    request.presolveConfig ?: route.request.presolveConfig,
                    cancellation = route.request.presolveCancellation.withAccounting(
                        if (request.presolveBudget !=
                            null
                        ) {
                            request.presolveCancellation
                        } else {
                            route.request.presolveCancellation
                        },
                    ).includingStop(request.presolveCancellation).includingStop(
                        invocation.cancellation),
                    budget = request.presolveBudget ?: route.request.presolveBudget,
                )
                OpenTheoryPipeline.execute(prepared, params, engine, request.cores, callbacks.onLinearIncumbent)
            }
            SourceExecutionResult.Linear(invocation, result)
        }

        is SourceProblemRoute.PolynomialTheory -> {
            val original = if (invocation.linearSource == null) {
                route.request
            } else {
                PolynomialTheoryRequest(
                    route.request.problem,
                    route.preparedPlan.linearWorkingPlan(),
                    gapTolerance = requireNotNull(invocation.linearSource).workingGapTolerance(),
                )
            }
            val params = request.polynomial.boundTo(invocation)
            if (original.resolvedModel().source.semantics.relaxesFeasibility &&
                invocation.linearSource?.acceptedModelExact != true
            ) {
                val numerical = executeNumericalPolynomial(invocation, original, params, request.nodeBudget,
                    callbacks.onLinearIncumbent)
                return when (numerical) {
                    NumericalPolynomialResult.Unsupported ->
                        SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
                    is NumericalPolynomialResult.Satisfaction ->
                        SourceExecutionResult.Polynomial(invocation, numerical.execution)
                    is NumericalPolynomialResult.Optimization ->
                        SourceExecutionResult.Linear(invocation, numerical.execution)
                }
            }
            val objective = invocation.workingLinearObjective
            val sense = if (invocation.maximizeSourceObjective) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
            val source = original.prepareSource(
                request.presolveConfig ?: PresolveConfig.DEFAULT,
                objective?.let { if (invocation.maximizeSourceObjective) it.negated() else it },
                request.presolveCancellation.includingStop(params.cancellation).includingStop(params.timeout),
                invocation.cancellation.includingStop(params.cancellation).includingStop(params.timeout),
                request.presolveBudget,
            )
            if (source.infeasible) {
                return SourceExecutionResult.Refuted(invocation).also { it.preparationStats = source.stats }
            }
            val prepared = original.afterSourcePreparation(source, params.cancellation.includingStop( params.timeout))
                ?: return SourceExecutionResult.Declined(invocation, TerminationReason.BudgetExhausted).also {
                    it.preparationStats = source.stats
                }
            val result = if (objective == null) {
                val exact = OpenTheoryPipeline.execute(prepared, params, engine, request.cores)
                SourceExecutionResult.Polynomial(invocation, exact)
            } else {
                val exact = OpenTheoryPipeline.optimize(
                    prepared,
                    objective,
                    params,
                    engine,
                    sense,
                    request.cores,
                    callbacks.onQuadraticIncumbent,
                )
                SourceExecutionResult.Quadratic(invocation, exact)
            }
            result.also { it.preparationStats = source.stats }
        }

        is SourceProblemRoute.UnsupportedOpen -> {
            if (invocation.source.semantics.relaxesFeasibility && invocation.linearSource?.acceptedModelExact != true) {
                return SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
            }
            SourceExecutionResult.Linear(
                invocation,
                executeSourceHeuristic(
                    invocation,
                    route.preparedPlan.linearWorkingPlan(),
                    request.theory.boundTo(invocation),
                    request.cores,
                    callbacks,
                ),
            )
        }

        SourceProblemRoute.Refuted -> SourceExecutionResult.Refuted(invocation)
    }
}

private fun executeSourceHeuristic(
    invocation: PreparedSourceInvocation,
    plan: PreparedSourcePlan,
    params: TheoryParams,
    cores: Int,
    callbacks: SourceExecutionCallbacks,
): OpenTheoryExecution = OpenTheoryPipeline.searchWithoutTheory(
    plan,
    params,
    invocation.request.finiteObjective(invocation.workingLinearObjective),
    invocation.request.engine,
    invocation.maximizeSourceObjective,
    cores,
    callbacks.onLinearIncumbent,
)

internal fun TheoryParams.boundTo(invocation: PreparedSourceInvocation): TheoryParams = copy(
    cancellation = cancellation.withAccounting(
        if (cancellation.accounting != null) cancellation else invocation.cancellation,
    ).includingStop( invocation.cancellation),
    timeout = timeout.includingStop( invocation.containingDeadline(timeout)),
)

private fun PolynomialTheoryParams.boundTo(invocation: PreparedSourceInvocation): PolynomialTheoryParams = copy(
    cancellation = cancellation.withAccounting(
        if (cancellation.accounting != null) cancellation else invocation.cancellation,
    ).includingStop(invocation.cancellation),
    timeout = timeout.includingStop( invocation.containingDeadline(timeout)),
)

private fun PreparedSourceInvocation.containingDeadline(timeout: ExecutionControl): ExecutionControl {
    val end =
        cancellation.deadline() ?: return ExecutionControl.Never
    return if (timeout.deadline() == end) ExecutionControl.Never else ExecutionControl.until(end)
}
