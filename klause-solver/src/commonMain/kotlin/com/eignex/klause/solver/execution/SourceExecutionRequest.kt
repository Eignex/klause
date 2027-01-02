package com.eignex.klause.solver.execution

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.solver.theory.TranscendentalTheoryParams
import com.eignex.klause.util.ExecutionControl

/** Typed execution controls for one already captured source invocation. */
class SourceExecutionRequest private constructor(
    /** Source and operation selected once by setup. */
    val invocation: PreparedSourceInvocation,
    // Builds the finite request, invoked only when finite execution is selected.
    internal val finiteRequest: ((FiniteSolveShape) -> FiniteSolveRequest)?,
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
    internal val tuning: EngineTuning = EngineTuning.DEFAULT,
    // Whether the search the source brings itself runs beside the engines.
    internal val sourceArm: Boolean = true,
    // Source-order Boolean pins preserved across compact numbered lifting.
    internal val numberedAssumptions: Assumptions = Assumptions.None,
) {
    internal fun withAssumptions(
        assumptions: Assumptions,
        numbered: Assumptions = Assumptions.None,
    ): SourceExecutionRequest {
        if (assumptions.isEmpty && assumptions.deductions.isEmpty && numbered.isEmpty) return this
        val nextTheory = theory.copy(assumptions = theory.assumptions.mergedWith(assumptions))
        val nextPoly = polynomial.copy(
            strategy = polynomial.strategy.copy(assumptions = polynomial.strategy.assumptions.mergedWith(assumptions)),
        )
        val nextInt = nonlinearInteger?.let {
            it.copy(
                polynomial = it.polynomial.copy(
                    strategy = it.polynomial.strategy.copy(
                        assumptions = it.polynomial.strategy.assumptions.mergedWith(assumptions),
                    ),
                ),
            )
        }
        val nextTrans = transcendental?.let {
            it.copy(strategy = it.strategy.copy(assumptions = it.strategy.assumptions.mergedWith(assumptions)))
        }
        return SourceExecutionRequest(
            invocation, finiteRequest, nextTheory, nextPoly, cores, presolveConfig, presolveCancellation,
            presolveBudget, nextInt, nextTrans, nodeBudget, policy, prepareOnly, tuning, sourceArm,
            numberedAssumptions.mergedWith(numbered),
        )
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
            prepareOnly, tuning, sourceArm, numberedAssumptions)
    }

    /**
     * Resolve common options once for the captured route. Omitted native limits use their parameter
     * types' defaults.
     */
    constructor(
        invocation: PreparedSourceInvocation,
        executionOptions: ExecutionOptions,
        finiteOptions: SourceFiniteOptions = SourceFiniteOptions(),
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
        finiteOptions, cores, randomSeed, nodeBudget, timeout, cancellation, presolveConfig,
        presolveCancellation, presolveBudget,
    )

    /** Resolve caller policy and common options for the captured source before constructing workers. */
    constructor(
        invocation: PreparedSourceInvocation,
        policy: SourceExecutionPolicy,
        executionOptions: ExecutionOptions = ExecutionOptions(),
        finiteOptions: SourceFiniteOptions = SourceFiniteOptions(),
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
            invocation, executionOptions, finiteOptions, randomSeed, nodeBudget, cores, timeout, cancellation,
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
        sourceArm = controls.sourceArm,
    )

    // Bind native controls to their captured source.
    @InternalKlauseApi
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

    // Bind native integer controls without replacing their polynomial or node ledger.
    internal constructor(
        invocation: PreparedSourceInvocation,
        nonlinearInteger: NonlinearIntegerTheoryParams,
        cores: Int = 1,
    ) : this(
        invocation, null, TheoryParams(), nonlinearInteger.polynomial, cores, null,
        ExecutionControl.Never, null, nonlinearInteger, null, nonlinearInteger.nodeBudget,
    )

    // Bind exact function controls without renewing the containing invocation.
    internal constructor(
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
        if (invocation.declineReason == null) {
            policy.validate(invocation.executionKind, invocation.request.engine, prepareOnly = prepareOnly,
                presolveConfig = presolveConfig,
                canonicalPolynomial = invocation.canonicalPolynomial)
        }
    }
}
