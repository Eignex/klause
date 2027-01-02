package com.eignex.klause.solver.execution

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration

// A complete finite solve request, from model preparation through engine execution.
@InternalKlauseApi
class FiniteSolveRequest(
    val shape: FiniteSolveShape,
    val engine: FiniteEngine,
    val presolveConfig: PresolveConfig,
    // Whether presolveConfig was selected explicitly.
    val explicitPresolveConfig: Boolean,
    val solutionSetSensitive: Boolean,
    val cancellation: ExecutionControl,
    // ExecutionControl applying only while the model is prepared.
    val presolveCancellation: ExecutionControl = cancellation,
    val presolveBudget: PresolveBudget?,
    val cores: Int,
    val executionOptions: ExecutionOptions,
    val randomSeed: Long?,
    val defaultArms: Int,
    val lpConfig: LpConfig,
    val nodeBudget: NodeBudget?,
    // Advisory wall-clock allowance supplied to fixed-backtrack LP components.
    val solveBudgetMillis: Long?,
    val allSolutions: Boolean,
    val solutionCap: Long?,
    // True after the frontend's shared wall-clock deadline has elapsed.
    val deadlineExceeded: () -> Boolean,
    val onEvent: ((SearchEvent) -> Unit)?,
    val onPortfolioEvent: ((worker: String, event: SearchEvent) -> Unit)?,
    // Told about each portfolio arm quarantined for a result the model refutes.
    val onPortfolioFault: ((ArmFault) -> Unit)? = null,
    // Tolerance semantics for continuous leaves: a check of a source-space sample (the model as the caller built
    // it, before presolve). When set, a float LP optimum may decide a leaf, and a float incumbent may stand, if the
    // check accepts it; null keeps exact semantics.
    val prepareOnly: Boolean = false,
    val toleranceCheck: ((Sample) -> Boolean)? = null,
) {
    private var capturedSourceControls: SourceFiniteControls? = null
    val sourceControls: SourceFiniteControls? get() = capturedSourceControls
    internal var sourceAssumptions: Assumptions = Assumptions.None

    constructor(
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

    // Source operation; a solution cap bounds enumeration without changing its identity.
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
    val lpSolveContext: LpSolveContext get() {
        val lpEngineTuning = executionOptions.tuning.lpEngine
        val invocation = shape.sourceInvocation ?: return LpSolveContext.forProblem(
            shape.problem,
            tuning = lpEngineTuning,
        )
        return LpSolveContext.finite(
            numerical = invocation.arithmetic == SourceArithmetic.NUMERICAL,
            feasibilityTolerance = invocation.source.semantics.effective.feasibilityTolerance
                .simplexFeasibilityTolerance(),
            tuning = lpEngineTuning,
        )
    }
}

/** The prepared model and terminal engine result of one finite solve. */
class FiniteSolveResult internal constructor(
    /** Canonical model preparation used for result qualification. */
    val preparation: FinitePipelinePreparation,
    /** Time spent preparing the canonical model and any private search view. */
    val preparationElapsed: Duration,
    /** Terminal result in source terms. */
    val outcome: FiniteSolveOutcome,
    @InternalKlauseApi
    val evidence: FiniteRunEvidence,
) {
    /** A result that no engine run stands behind. */
    constructor(
        preparation: FinitePipelinePreparation,
        preparationElapsed: Duration,
        outcome: FiniteSolveOutcome,
    ) : this(preparation, preparationElapsed, outcome, FiniteRunEvidence())

    /** Whether the resolved working strategy admits a complete search arm; absent before strategy resolution. */
    val completeSearchAdmitted: Boolean? get() = evidence.completeSearchAdmitted
}

// What the engines of a finite run establish beside its public outcome.
@InternalKlauseApi
data class FiniteRunEvidence(
    val completeSearchAdmitted: Boolean? = null,
    val nativeSourceResult: SolveResult? = null,
    val nativeSourceMinimum: MinimizeResult? = null,
    val componentBound: BigFraction? = null,
    // The objective's own value of the outcome's best sample.
    val bestScore: Double? = null,
)

/** Streaming hooks exposed by the finite solve facade. */
class FiniteSolveCallbacks(
    /** A satisfying assignment or fixed-route improving incumbent. */
    val onSample: (Sample) -> Unit,
    /** A portfolio improving incumbent. */
    val onImprovement: (FiniteSolveImprovement) -> Unit,
)

internal fun FiniteSolveCallbacks.reconstructing(
    lift: (Sample) -> Sample,
    publish: (Sample) -> Unit = { onSample(lift(it)) },
): FiniteSolveCallbacks = FiniteSolveCallbacks(publish) {
    onImprovement(FiniteSolveImprovement(lift(it.sample), it.workerLabel, it.elapsedMs, it.objective))
}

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

        internal fun revised(
            verdict: FiniteSolveVerdict = this.verdict,
            stats: SolveStats = this.stats,
            bestSample: Sample? = this.bestSample,
            unboundedDirection: List<BigFraction>? = this.unboundedDirection,
            gapBound: BigFraction? = this.gapBound,
        ): Completed = Completed(verdict, stats, solutions, bestSample, elapsedMs, unboundedDirection, gapBound)
            .withTerminationReason(terminationReason)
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
