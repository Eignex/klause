package com.eignex.klause.solver.execution

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.portfolio.FiniteObjectiveBound
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration

/** A complete finite solve request, from model preparation through engine execution. */
class FiniteSolveRequest(
    /** Source-independent model data supplied by the frontend. */
    val shape: FiniteSolveShape,
    /** Finite engine route selected by the frontend. */
    val engine: FiniteEngine,
    /** Presolve configuration requested by the caller. */
    val presolveConfig: PresolveConfig,
    /** Whether [presolveConfig] was selected explicitly. */
    val explicitPresolveConfig: Boolean,
    /** Whether the caller needs the exact solution set. */
    val solutionSetSensitive: Boolean,
    /** ExecutionControl shared by every engine worker. */
    val cancellation: ExecutionControl,
    /** ExecutionControl applying only while the model is prepared. */
    val presolveCancellation: ExecutionControl = cancellation,
    /** Optional budget allocated to preparation. */
    val presolveBudget: PresolveBudget?,
    /** Portfolio worker count. */
    val cores: Int,
    /** Immutable engine tuning settings. */
    val executionOptions: ExecutionOptions,
    /** Optional random seed. */
    val randomSeed: Long?,
    /** Default portfolio arm count. */
    val defaultArms: Int,
    /** Maximum LP emphasis for the selected route. */
    val lpConfig: LpConfig,
    /** Entering-column policy for exactly zero-objective LP solves. */
    val zeroObjectivePricing: LpZeroObjectivePricing,
    /** Invocation-wide node allowance. */
    val nodeBudget: NodeBudget?,
    /** Advisory wall-clock allowance supplied to fixed-backtrack LP components. */
    val solveBudgetMillis: Long?,
    /** Whether satisfaction should enumerate models. */
    val allSolutions: Boolean,
    /** Optional cap applied to satisfaction enumeration. */
    val solutionCap: Long?,
    /** True after the frontend's shared wall-clock deadline has elapsed. */
    val deadlineExceeded: () -> Boolean,
    /** Optional fixed-backtrack engine event sink. */
    val onEvent: ((SearchEvent) -> Unit)?,
    /** Optional per-worker portfolio engine event sink. */
    val onPortfolioEvent: ((worker: String, event: SearchEvent) -> Unit)?,
    /** Told about each portfolio arm quarantined for a result the model refutes. */
    val onPortfolioFault: ((ArmFault) -> Unit)? = null,
    /** Whether to stop after preparation. */
    val prepareOnly: Boolean = false,
    /**
     * Tolerance semantics for continuous leaves: a check of a source-space sample (the model as the caller built
     * it, before presolve). When set, a float LP optimum may decide a leaf, and a float incumbent may stand, if the
     * check accepts it; `null` keeps exact semantics.
     */
    val toleranceCheck: ((Sample) -> Boolean)? = null,
) {
    private var capturedSourceControls: SourceFiniteControls? = null
    internal val sourceControls: SourceFiniteControls? get() = capturedSourceControls

    internal constructor(
        shape: FiniteSolveShape,
        controls: SourceFiniteControls,
        deadlineExceeded: () -> Boolean = { controls.cancellation.deadline()?.hasPassedNow() == true },
    ) : this(
        shape = shape,
        engine = controls.engine,
        presolveConfig = PresolveConfig.NONE,
        explicitPresolveConfig = true,
        solutionSetSensitive = true,
        cancellation = controls.cancellation,
        presolveBudget = null,
        cores = 1,
        executionOptions = ExecutionOptions(),
        randomSeed = controls.randomSeed,
        defaultArms = 1,
        lpConfig = LpConfig.OFF,
        zeroObjectivePricing = (controls as? SourceFiniteControls.Backtrack)?.params?.zeroObjectivePricing
            ?: LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
        nodeBudget = controls.nodeBudget,
        solveBudgetMillis = (controls as? SourceFiniteControls.Backtrack)?.params?.solveBudgetMillis,
        allSolutions = false,
        solutionCap = 1L,
        deadlineExceeded = deadlineExceeded,
        onEvent = null,
        onPortfolioEvent = null,
    ) {
        require(shape.sourceInvocation?.source?.originalSource is Problem &&
            operation in setOf(ExecutionOperation.SATISFY, ExecutionOperation.OPTIMIZE)
        ) { "native finite controls require their captured factor-source operation" }
        capturedSourceControls = controls
    }

    /** Source operation; a solution cap bounds enumeration without changing its identity. */
    val operation: ExecutionOperation = shape.sourceInvocation?.operation ?: when {
        shape.optimize -> ExecutionOperation.OPTIMIZE
        allSolutions || (solutionCap ?: 1L) > 1L -> ExecutionOperation.ENUMERATE
        else -> ExecutionOperation.SATISFY
    }

    init {
        shape.sourceInvocation?.requireFiniteExecution(shape, engine, operation)
        require(
            shape.sourceInvocation == null || shape.optimize || operation != ExecutionOperation.SATISFY ||
                (!allSolutions && (solutionCap ?: 1L) <= 1L),
        ) { "enumeration needs its captured source operation" }
    }

    // The arithmetic every engine of this request decides its LPs in: the one stored with the source's route, or, for a
    // model handed over without one, the one its own tolerance selects. Under a positive feasibility tolerance LP
    // deductions hold within tolerances; every other source, and `--exact`, which zeroes it, certifies them exactly.
    internal val lpSolveContext: LpSolveContext get() {
        val invocation = shape.sourceInvocation ?: return LpSolveContext.forProblem(shape.problem)
        return LpSolveContext.finite(
            numerical = invocation.arithmetic == SourceArithmetic.NUMERICAL,
            feasibilityTolerance = invocation.source.semantics.effective.feasibilityTolerance
                .simplexFeasibilityTolerance(),
        )
    }

    /** Captured frontend `key=value` parameters; empty for directly typed options. */
    val engineParams: List<String> get() = executionOptions.originalPairs.toList()

    /** Build the request from repeatable frontend `key=value` parameters. */
    constructor(
        shape: FiniteSolveShape,
        engine: FiniteEngine,
        presolveConfig: PresolveConfig,
        explicitPresolveConfig: Boolean,
        solutionSetSensitive: Boolean,
        cancellation: ExecutionControl,
        presolveCancellation: ExecutionControl = cancellation,
        presolveBudget: PresolveBudget?,
        cores: Int,
        engineParams: List<String>,
        randomSeed: Long?,
        defaultArms: Int,
        lpConfig: LpConfig,
        zeroObjectivePricing: LpZeroObjectivePricing,
        nodeBudget: NodeBudget?,
        solveBudgetMillis: Long?,
        allSolutions: Boolean,
        solutionCap: Long?,
        deadlineExceeded: () -> Boolean,
        onEvent: ((SearchEvent) -> Unit)?,
        onPortfolioEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        onPortfolioFault: ((ArmFault) -> Unit)? = null,
        prepareOnly: Boolean = false,
        toleranceCheck: ((Sample) -> Boolean)? = null,
    ) : this(
        shape = shape,
        engine = engine,
        presolveConfig = presolveConfig,
        explicitPresolveConfig = explicitPresolveConfig,
        solutionSetSensitive = solutionSetSensitive,
        cancellation = cancellation,
        presolveCancellation = presolveCancellation,
        presolveBudget = presolveBudget,
        cores = cores,
        executionOptions = ExecutionOptions.parse(engineParams),
        randomSeed = randomSeed,
        defaultArms = defaultArms,
        lpConfig = lpConfig,
        zeroObjectivePricing = zeroObjectivePricing,
        nodeBudget = nodeBudget,
        solveBudgetMillis = solveBudgetMillis,
        allSolutions = allSolutions,
        solutionCap = solutionCap,
        deadlineExceeded = deadlineExceeded,
        onEvent = onEvent,
        onPortfolioEvent = onPortfolioEvent,
        onPortfolioFault = onPortfolioFault,
        prepareOnly = prepareOnly,
        toleranceCheck = toleranceCheck,
    )
}

/** The prepared model and terminal engine result of one finite solve. */
class FiniteSolveResult(
    /** Canonical model preparation used for result qualification. */
    val preparation: FinitePipelinePreparation,
    /** Time spent preparing the canonical model and any private search view. */
    val preparationElapsed: Duration,
    /** Terminal result in source terms. */
    val outcome: FiniteSolveOutcome,
) {
    private var completeSearch: Boolean? = null

    /** Whether the resolved working strategy admits a complete search arm; absent before strategy resolution. */
    val completeSearchAdmitted: Boolean? get() = completeSearch

    internal fun bindCompleteSearchAdmission(value: Boolean?) {
        completeSearch = value
    }

    private var retainedSourceResult: SolveResult? = null
    internal val nativeSourceResult: SolveResult? get() = retainedSourceResult
    private var retainedSourceMinimum: MinimizeResult? = null
    internal val nativeSourceMinimum: MinimizeResult? get() = retainedSourceMinimum
    internal var nativeObjectiveBound: FiniteObjectiveBound? = null
    internal var componentBound: BigFraction? = null

    // The caller's own value of the outcome's best sample.
    internal var bestScore: Double? = null

    internal constructor(
        preparation: FinitePipelinePreparation,
        preparationElapsed: Duration,
        outcome: FiniteSolveOutcome,
        nativeSourceResult: SolveResult?,
    ) : this(preparation, preparationElapsed, outcome) {
        retainedSourceResult = nativeSourceResult
    }

    internal constructor(
        preparation: FinitePipelinePreparation,
        preparationElapsed: Duration,
        outcome: FiniteSolveOutcome,
        nativeSourceResult: SolveResult?,
        nativeSourceMinimum: MinimizeResult?,
    ) : this(preparation, preparationElapsed, outcome, nativeSourceResult) {
        retainedSourceMinimum = nativeSourceMinimum
    }
}

/** Streaming hooks exposed by the finite solve facade. */
class FiniteSolveCallbacks(
    /** A satisfying assignment or fixed-route improving incumbent. */
    val onSample: (Sample) -> Unit,
    /** A portfolio improving incumbent. */
    val onImprovement: (FiniteSolveImprovement) -> Unit,
)

/** A portfolio improvement exposed by the finite solve facade. */
class FiniteSolveImprovement(
    /** Improving assignment in the source model. */
    val sample: Sample,
    /** Label of the portfolio worker that produced the assignment. */
    val workerLabel: String,
    /** Elapsed milliseconds since portfolio minimization began. */
    val elapsedMs: Long,
    /** Engine-normalized objective value at [sample]. */
    val objective: Double,
)

/** Terminal outcome exposed by the finite solve facade. */
sealed class FiniteSolveOutcome {
    /** Preparation was inspected without executing an engine. */
    data object PreparedOnly : FiniteSolveOutcome()

    /** The engine route was inspected instead of executed. */
    class DryRun(
        /** Heading printed before [lines]. */
        val heading: String,
        /** Render-ready dry-run detail lines. */
        val lines: List<String>,
    ) : FiniteSolveOutcome()

    /** A completed solve. */
    class Completed(
        /** Final finite-search verdict. */
        val verdict: FiniteSolveVerdict,
        /** Aggregate engine statistics. */
        val stats: SolveStats,
        /** Number of streamed models. */
        val solutions: Long,
        /** Best source-model assignment, when optimization found one. */
        val bestSample: Sample?,
        /** Elapsed engine execution time. */
        val elapsedMs: Long,
        /**
         * On [FiniteSolveVerdict.UNBOUNDED], the source-model ray of the continuous variables, indexed by real
         * variable id, along which [bestSample] stays feasible and the objective strictly decreases.
         */
        val unboundedDirection: List<BigFraction>? = null,
        /**
         * On [FiniteSolveVerdict.OPTIMAL] within the optimality gap, the proved source-model bound below the objective
         * of [bestSample] in minimization direction; null for an exact optimum.
         */
        val gapBound: BigFraction? = null,
    ) : FiniteSolveOutcome() {
        private var recordedReason: TerminationReason? = null

        /** Recorded cause of an incomplete result; absent for a definitive verdict. */
        val terminationReason: TerminationReason? get() = recordedReason

        internal fun withTerminationReason(reason: TerminationReason?): Completed = apply { recordedReason = reason }
    }
}

/** Verdict vocabulary exposed by the finite solve facade. */
enum class FiniteSolveVerdict {
    /** A satisfying assignment was found. */
    SAT,

    /** The model was proven infeasible. */
    UNSAT,

    /** No definitive result was produced. */
    UNKNOWN,

    /** An optimum was proven. */
    OPTIMAL,

    /** A feasible incumbent was found without an optimality proof. */
    BEST_FOUND,

    /** A feasible assignment and a ray along which the objective descends without limit were proven. */
    UNBOUNDED,
}
