package com.eignex.klause.lp.backtrack

import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.backtrack.BacktrackLeafOutcome
import com.eignex.klause.backtrack.BacktrackLeafRequest
import com.eignex.klause.backtrack.BacktrackRealLeaf
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.relaxation.LeafRealResult
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.lp.requiresRealSourceCheck
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.validation.RealOptimizationResult
import com.eignex.klause.solver.validation.RealOptimizationStop
import com.eignex.klause.solver.validation.exactRealCosts
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.theory.AbsRealCompletion
import com.eignex.klause.theory.RealLeafOptimization
import com.eignex.klause.theory.leafLinearEncodingProvider
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep
import com.eignex.util.arrays.emptyDoubleArray

// Completes the real coordinates of a discrete leaf: the leaf LP first, then the exact searches for a leaf the LP
// leaves undecided. In a pausable run both stop at a slice boundary, and the traversal returns to the same leaf until
// finishLeaf or abandon. Solvers and paused work belong to the run's resources.
internal class RealLeafCompletion(
    private val request: BacktrackLeafRequest,
    private val context: LpSolveContext,
    private val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
) : BacktrackRealLeaf {
    private val problem = request.problem
    private val objective = request.objective
    private val pricing = LpPricingOptions(request.params.randomSeed ?: 0L)
    private val sink = request.sink.lp

    // Work of the exact searches, which the run charges as LP work. The leaf LP reports its own through the sink.
    override var work = 0L
        private set

    // The last lack of resources that ended an optimization short of a decision.
    override var resourceStop: TerminationReason? = null
        private set

    private var solver: LeafRealSolver? = null
    private var pendingSolve: WorkCursor<LeafRealResult>? = null
    private var pendingResult: LeafRealResult? = null

    private val integralObjective = objective.realCoefficientValues.all { it == 0.0 }
    private val realCosts =
        if (integralObjective) null else exactRealCosts(objective.realCoefficientValues, problem.numRealVars)
    private val choices = when {
        integralObjective && problem.requiresRealCompletionSearch() -> AbsRealCompletion(problem)
        realCosts != null && problem.statesRealChoices() -> AbsRealCompletion(problem)
        else -> null
    }
    private var pendingOptimization: RealLeafOptimization? = null
    private var searchedOutcome: BacktrackLeafOutcome? = null
    private var stoppedOutcome: BacktrackLeafOutcome? = null

    // Whether a leaf's completion is under way and the traversal must return to it before anything else.
    override val pending: Boolean
        get() = pendingSolve != null || pendingResult != null || pendingOptimization != null

    // Whether a leaf's real optimization paused at a slice boundary and resumes with its leaf.
    override val optimizationPending: Boolean get() = pendingOptimization != null

    // The leaf LP alone, run to its end or to the work limit, where it stays undecided.
    override fun complete(sample: Sample, cancellation: ExecutionControl, workLimit: Long): BacktrackLeafOutcome =
        toOutcome(completeRaw(sample, cancellation, workLimit))

    private fun completeRaw(sample: Sample, cancellation: ExecutionControl, workLimit: Long = 0L): LeafRealResult =
        leafSolver().openSolve(sample, cancellation, request.toleranceCheck(), workLimit = workLimit).use { cursor ->
            when (val step = cursor.advance(workLimit)) {
                is WorkStep.Completed -> checked(sample, step.value)
                WorkStep.Paused -> LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            }
        }

    override fun search(sample: Sample): BacktrackLeafOutcome? {
        searchedOutcome?.let { return it }
        val real = if (request.pausable) advance(sample) ?: return null else completeRaw(sample, request.runEndToken())
        // The tolerance check can change while the caller supplies an exact objective bound.
        val search = choices
        val undecided = when (real.verdict) {
            LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND -> true
            LpVerdict.FEASIBLE -> realCosts != null
            else -> false
        }
        if (!undecided || search == null || context.numericalDeductions ||
            request.toleranceCheck().permitsToleranceOptimum()
        ) return toOutcome(real)
        val stop = request.runEndToken()
        var reason: RealOptimizationStop? = null
        val checked = if (realCosts == null) {
            search.checkedLeaf(sample, stop, context, realArithmetic) { work += it }
        } else {
            val optimization = pendingOptimization ?: search.optimize(sample, realCosts, context)
                .also { pendingOptimization = it }
            val allowance = if (request.pausable) request.slice.remainingLpWork() else null
            if (allowance == 0L) return null
            val before = optimization.work
            val step = optimization.advance(stop, allowance ?: 0L) {
                request.pausable && !request.slice.workBounded && request.sliceExpired()
            }
            work += optimization.work - before
            if (step is WorkStep.Paused) return null
            pendingOptimization = null
            optimization.close()
            val result = (step as WorkStep.Completed).value
            reason = (result as? RealOptimizationResult.Undecided)?.stop
            search.checkedOptimum(sample, result, realArithmetic, objective)
        }
        val outcome = toOutcome(checked ?: real)
        if (!stop()) {
            if (request.pausable) searchedOutcome = outcome
            if (reason != null && reason != RealOptimizationStop.CANCELLED) {
                resourceStop = when (reason) {
                    RealOptimizationStop.WORK, RealOptimizationStop.PIVOTS -> TerminationReason.BudgetExhausted
                    RealOptimizationStop.TIME -> TerminationReason.Timeout
                    else -> TerminationReason.RepresentationDeclined
                }
                stoppedOutcome = outcome
            }
        }
        return outcome
    }

    override fun stoppedAt(outcome: BacktrackLeafOutcome): Boolean = outcome === stoppedOutcome

    override fun finishLeaf() {
        pendingResult = null
        searchedOutcome = null
        stoppedOutcome = null
        val optimization = pendingOptimization
        pendingOptimization = null
        optimization?.close()
    }

    override fun abandon() {
        val pending = pendingSolve
        pendingSolve = null
        runAll(::finishLeaf, { pending?.close() })
    }

    override fun forgetStops() {
        resourceStop = null
        stoppedOutcome = null
    }

    override fun releaseSolvers() {
        solver?.releaseSolvers()
    }

    private fun toOutcome(result: LeafRealResult): BacktrackLeafOutcome = when (result.verdict) {
        LpVerdict.INFEASIBLE -> BacktrackLeafOutcome.Infeasible
        LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND -> BacktrackLeafOutcome.Indeterminate(
            uncertifiedReals = result.uncertifiedReals,
            unattainedInfimum = result.unattainedInfimum,
            label = result.verdict.name,
        )
        LpVerdict.UNBOUNDED -> BacktrackLeafOutcome.Unbounded(
            reals = result.reals,
            exactReals = result.exactReals,
            direction = checkNotNull(result.direction),
        )
        LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM -> BacktrackLeafOutcome.Completed(
            reals = result.reals,
            exactReals = result.exactReals,
            optimal = result.verdict == LpVerdict.ATTAINED_OPTIMUM || result.verdict == LpVerdict.TOLERANCE_OPTIMUM,
            uncertifiedReals = result.uncertifiedReals,
            unattainedInfimum = result.unattainedInfimum,
        )
    }

    private fun leafSolver(): LeafRealSolver = solver ?: LeafRealSolver(
        problem,
        objective,
        sink,
        context,
        pricing,
        encodingProvider = problem.selectedEncoderProjections().leafLinearEncodingProvider(),
    ).also {
        request.resources.own(it)
        request.resources.own(AutoCloseable { abandon() })
        solver = it
    }

    private fun advance(sample: Sample): LeafRealResult? {
        pendingResult?.let { return it }
        val cursor = pendingSolve ?: leafSolver().openSolve(sample, request.runEndToken(), request.toleranceCheck())
            .also { pendingSolve = it }
        val allowance = request.slice.remainingLpWork()
        if (allowance == 0L) return null
        val step = cursor.advance(allowance ?: 0L) { !request.slice.workBounded && request.sliceExpired() }
        return when (step) {
            WorkStep.Paused -> null
            is WorkStep.Completed -> {
                pendingSolve = null
                cursor.close()
                checked(sample, step.value).also { pendingResult = it }
            }
        }
    }

    private fun checked(sample: Sample, result: LeafRealResult): LeafRealResult {
        if (!result.hasPoint || problem.factorProjections?.requiresRealSourceCheck != true) return result
        val completed = sample.copy(reals = result.reals, exactReals = result.exactReals)
        val tolerated = result.toleranceCompletion &&
            request.toleranceCheck()?.invoke(completed) == true
        val exactAccepted =
            verifyRealCoordinates(problem, completed, realArithmetic = realArithmetic) is Verification.Accepted
        return if (tolerated || exactAccepted)
            result
        else
            LeafRealResult(LpVerdict.INDETERMINATE, doubleArrayOf())
    }
}
