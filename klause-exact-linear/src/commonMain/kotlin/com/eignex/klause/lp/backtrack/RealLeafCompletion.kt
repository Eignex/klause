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
import com.eignex.klause.lp.relaxation.provesUnbounded
import com.eignex.klause.lp.requiresRealSourceCheck
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.validation.RealCompletionOptimization
import com.eignex.klause.solver.validation.RealOptimizationResult
import com.eignex.klause.solver.validation.RealOptimizationStep
import com.eignex.klause.solver.validation.RealOptimizationStop
import com.eignex.klause.solver.validation.exactRealCosts
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.theory.AbsRealCompletion
import com.eignex.klause.theory.leafLinearEncodingProvider
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.numbers.BigFraction

// Completes the real coordinates of a discrete leaf: the leaf LP first, then the exact searches for a leaf the LP
// leaves undecided. In a pausable run both stop at a slice boundary, and the traversal returns to the same leaf until
// finishLeaf or abandon. Solvers and paused work belong to the run's resources.
internal class RealLeafCompletion(
    request: BacktrackLeafRequest,
    private val context: LpSolveContext,
    private val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
) : BacktrackRealLeaf {
    private val problem = request.problem
    private val objective = request.objective
    private val pricing = LpPricingOptions(request.params.randomSeed ?: 0L)
    private val sink = request.sink.lp
    private val resources = request.resources
    private val slice = request.slice
    private val pausable = request.pausable
    private val sliceExpired = request.sliceExpired
    private val runEndToken = request.runEndToken

    // Read at each use: it is absent while an exact objective bound is supplied.
    private val toleranceCheck = request.toleranceCheck

    // Work of the exact searches, which the run charges as LP work. The leaf LP reports its own through the sink.
    override var work = 0L
        private set

    // The last lack of resources that ended an optimization short of a decision.
    override var resourceStop: TerminationReason? = null
        private set

    private var solver: LeafRealSolver? = null
    private var pendingSolve: WorkCursor<LeafRealResult>? = null
    private var pendingResult: LeafRealResult? = null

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
    private var stoppedLeaf: LeafRealResult? = null
    private var stoppedOutcome: BacktrackLeafOutcome? = null

    // Under a tolerance a leaf keeps what its float LP decides: the exact searches run only where acceptance reads the
    // source exactly.
    private val exactLeafSearch: Boolean get() =
        !context.numericalDeductions && !toleranceCheck().permitsToleranceOptimum()

    init {
        resources.own(AutoCloseable { clearOptimization() })
    }

    // Whether a leaf's completion is under way and the traversal must return to it before anything else.
    override val pending: Boolean
        get() = pendingSolve != null || pendingResult != null || pendingOptimization != null

    // Whether a leaf's real optimization paused at a slice boundary and resumes with its leaf.
    override val optimizationPending: Boolean get() = pendingOptimization != null

    // The leaf LP alone, run to its end or to the work limit, where it stays undecided.
    override fun complete(sample: Sample, cancellation: ExecutionControl, workLimit: Long): BacktrackLeafOutcome =
        toOutcome(completeRaw(sample, cancellation, workLimit))

    private fun completeRaw(sample: Sample, cancellation: ExecutionControl, workLimit: Long = 0L): LeafRealResult =
        leafSolver().openSolve(sample, cancellation, toleranceCheck(), workLimit = workLimit).use { cursor ->
            when (val step = cursor.advance(workLimit)) {
                is WorkStep.Completed -> checked(sample, step.value)
                WorkStep.Paused -> LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            }
        }

    // The leaf after its searches, or null when it paused at a slice boundary.
    override fun search(sample: Sample): BacktrackLeafOutcome? {
        val real = if (pausable) advance(sample) ?: return null else completeRaw(sample, runEndToken())
        val result = searched(sample, real) ?: return null
        val outcome = toOutcome(result)
        if (result === stoppedLeaf) stoppedOutcome = outcome
        return outcome
    }

    // Whether outcome is the leaf an optimization gave up on for lack of resources.
    override fun stoppedAt(outcome: BacktrackLeafOutcome): Boolean = outcome === stoppedOutcome

    // The traversal is done with the leaf. Its last solve has completed.
    override fun finishLeaf() {
        pendingResult = null
        stoppedLeaf = null
        stoppedOutcome = null
        clearOptimization()
    }

    // Drops a leaf the traversal does not return to.
    override fun abandon() {
        val pending = pendingSolve
        pendingSolve = null
        pendingResult = null
        stoppedOutcome = null
        clearOptimization()
        pending?.close()
    }

    override fun forgetStops() {
        resourceStop = null
        stoppedLeaf = null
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
        resources.own(it)
        resources.own(AutoCloseable {
            val pending = pendingSolve
            pendingSolve = null
            pendingResult = null
            pending?.close()
        })
        solver = it
    }

    private fun advance(sample: Sample): LeafRealResult? {
        pendingResult?.let { return it }
        val cursor = pendingSolve ?: leafSolver().openSolve(sample, runEndToken(), toleranceCheck())
            .also { pendingSolve = it }
        val allowance = slice.remainingLpWork()
        if (allowance == 0L) return null
        return when (val step = cursor.advance(allowance ?: 0L, { !slice.workBounded && sliceExpired() })) {
            WorkStep.Paused -> null
            is WorkStep.Completed -> {
                pendingSolve = null
                cursor.close()
                checked(sample, step.value).also { pendingResult = it }
            }
        }
    }

    private fun clearOptimization() {
        val pending = pendingOptimization
        pendingOptimization = null
        pending?.close()
    }

    // The leaf after its searches, or null when its optimization paused at a slice boundary.
    private fun searched(sample: Sample, real: LeafRealResult): LeafRealResult? {
        if (real === searchedResult) return real
        val costs = realCosts ?: return integralLeaf(sample, real)
        when (real.verdict) {
            LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM, LpVerdict.UNBOUNDED, LpVerdict.INFEASIBLE ->
                return real
            else -> Unit
        }
        val optimization = pendingOptimization
            ?: choiceSearch?.takeIf { exactLeafSearch }?.optimize(sample, costs, context)
                ?.also { pendingOptimization = it }
            ?: return real
        val stop = runEndToken()
        val before = optimization.work
        val step = if (pausable) {
            val allowance = slice.remainingLpWork()
            if (allowance == 0L) return null
            optimization.advance(stop, allowance ?: 0L) { !slice.workBounded && sliceExpired() }
        } else optimization.advance(stop)
        work += optimization.work - before
        val result = (step as? RealOptimizationStep.Completed)?.result ?: return null
        clearOptimization()
        val searched = optimizedLeaf(sample, real, result)
        if (!stop()) {
            val stopReason = when ((result as? RealOptimizationResult.Undecided)?.stop) {
                RealOptimizationStop.WORK, RealOptimizationStop.PIVOTS -> TerminationReason.BudgetExhausted
                RealOptimizationStop.ALLOCATION, RealOptimizationStop.DIMENSION, RealOptimizationStop.SCALAR ->
                    TerminationReason.RepresentationDeclined
                RealOptimizationStop.TIME -> TerminationReason.Timeout
                RealOptimizationStop.CANCELLED, null -> null
            }
            if (stopReason != null) {
                resourceStop = stopReason
                stoppedLeaf = searched
            }
            cacheSearched(searched)
        }
        return searched
    }

    // The leaf an optimization decided, with each point checked exactly against the source.
    private fun optimizedLeaf(sample: Sample, real: LeafRealResult, result: RealOptimizationResult): LeafRealResult {
        fun accepted(point: Sample) =
            verifyRealCoordinates(problem, point, realArithmetic = realArithmetic) is Verification.Accepted

        // A point without an optimality proof completes the leaf without deciding it.
        fun incomplete(point: Sample, infimum: BigFraction? = null) =
            LeafRealResult(LpVerdict.FEASIBLE, point.reals, point.exactReals, unattainedInfimum = infimum)

        return when (result) {
            RealOptimizationResult.Refuted -> LeafRealResult(LpVerdict.INFEASIBLE, doubleArrayOf())
            is RealOptimizationResult.Optimum -> sample.withExactReals(result.reals).takeIf(::accepted)?.let { point ->
                LeafRealResult(LpVerdict.ATTAINED_OPTIMUM, point.reals, result.reals)
            } ?: real
            is RealOptimizationResult.Unbounded -> {
                val point = sample.withExactReals(result.reals)
                when {
                    !accepted(point) -> real
                    problem.provesUnbounded(objective, point, result.direction) ->
                        LeafRealResult(LpVerdict.UNBOUNDED, point.reals, result.reals, result.direction)
                    else -> incomplete(point)
                }
            }
            is RealOptimizationResult.Undecided -> result.incumbent?.let(sample::withExactReals)?.takeIf(::accepted)
                ?.let { incomplete(it, result.infimum) } ?: real
        }
    }

    private fun integralLeaf(sample: Sample, real: LeafRealResult): LeafRealResult {
        if (real.verdict != LpVerdict.INDETERMINATE && real.verdict != LpVerdict.CERTIFIED_BOUND) return real
        val search = leafSearch?.takeIf { exactLeafSearch } ?: return real
        val stop = runEndToken()
        val completed = search.complete(sample, stop, null, context)
        work += completed.work
        val searched = when (val result = completed.result) {
            AbsRealCompletion.Result.Refuted -> LeafRealResult(LpVerdict.INFEASIBLE, doubleArrayOf())
            AbsRealCompletion.Result.Undecided -> real
            is AbsRealCompletion.Result.Witness -> {
                val point = sample.withExactReals(result.reals)
                if (verifyRealCoordinates(problem, point, realArithmetic = realArithmetic) !is Verification.Accepted) {
                    real
                } else LeafRealResult(LpVerdict.ATTAINED_OPTIMUM, point.reals, result.reals)
            }
        }
        if (!stop()) cacheSearched(searched)
        return searched
    }

    private fun cacheSearched(result: LeafRealResult) {
        searchedResult = result
        pendingResult = result
    }

    private fun checked(sample: Sample, result: LeafRealResult): LeafRealResult {
        if (problem.factorProjections?.requiresRealSourceCheck != true || result.verdict !in setOf(
                LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM, LpVerdict.UNBOUNDED,
            )
        )
            return result
        val completed = sample.copy(reals = result.reals, exactReals = result.exactReals)
        val tolerated = result.toleranceCompletion &&
            toleranceCheck()?.invoke(completed) == true
        val exactAccepted =
            verifyRealCoordinates(problem, completed, realArithmetic = realArithmetic) is Verification.Accepted
        return if (tolerated || exactAccepted)
            result
        else
            LeafRealResult(LpVerdict.INDETERMINATE, doubleArrayOf())
    }
}

internal fun Sample.withExactReals(reals: List<BigFraction>): Sample =
    copy(reals = DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)
