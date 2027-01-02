package com.eignex.klause.theory.completion

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.LeafRealResult
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.lpWorkToMoves
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.search.ResumableCandidateCompletion
import com.eignex.klause.solver.search.after
import com.eignex.klause.solver.validation.DiscreteFloatRows
import com.eignex.klause.solver.validation.decide
import com.eignex.klause.solver.validation.exactRealCosts
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStats
import com.eignex.klause.theory.AbsRealCompletion
import com.eignex.klause.theory.TheoryLeafLinearEncoding
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep

// Completes a local-search candidate the way a backtrack leaf is completed: pin every Boolean and integer column
// and solve the residual LP over the continuous columns. The candidate's own continuous values are only guesses.
// An exact point is a witness outright; a tolerance-only point only when toleranceCheck accepts it. A solve that
// cancellation cuts short decides nothing. Under a tolerance the float LP decides the candidate alone: the exact
// searches over the choices of the real relations run only where acceptance reads the source exactly.
@InternalKlauseApi
class LeafRealCompletion(
    private val problem: Problem,
    private val objective: LinearObjective?,
    private val toleranceCheck: ((Sample) -> Boolean)?,
    numericalLp: Boolean = problem.semantics.relaxesFeasibility,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    private val context: LpSolveContext = LpSolveContext.forProblem(problem, numericalLp, tuning = lpEngineTuning)
        .copy(sparsePointRecovery = !toleranceCheck.permitsToleranceOptimum()),
    private val encoders: PreparedFactorProjections = problem.selectedEncoderProjections(),
    private val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
) : ResumableCandidateCompletion, AutoCloseable {
    constructor(problem: Problem, objective: LinearObjective?) : this(problem, objective, null)

    private val encoding = LinearCompletionEncoding(encoders)
    private val discreteRows = DiscreteFloatRows(problem)
    private val exactChoices = !context.numericalDeductions && !toleranceCheck.permitsToleranceOptimum()
    private val completesByChoice = problem.factors.any {
        (it is Abs && it.isReal) || (it is ArrayMinMax && it.isReal && it.leafEnforced)
    }
    private val absCompletion = if (exactChoices && completesByChoice) AbsRealCompletion(problem, encoders) else null
    private val realFactors = problem.factors.indices.filter { problem.factors[it].variables.reals.isNotEmpty() }
        .toIntArray()
    private var solver: LeafRealSolver? = null
    private var closed = false

    private fun leafSolver(): LeafRealSolver {
        check(!closed) { "leaf real completion is closed" }
        return solver ?: LeafRealSolver(
            problem,
            objective,
            sink = null,
            context = context,
            citeFloatInfeasibility = true,
        ).also { solver = it }
    }

    // The objective's exact costs over the reals, when it reads one, and the exact search over the choices of the real
    // relations that minimizes them where the source has such choices.
    private val realCosts = objective?.let { exactRealCosts(it.realCoefficientValues, problem.numRealVars) }
        ?.takeIf { costs -> costs.any { !it.isZero } }
    private val choiceSearch = if (exactChoices && realCosts != null && problem.statesRealChoices()) {
        absCompletion ?: AbsRealCompletion(problem, encoders)
    } else null
    var observeLp: ((LpVerdict, LpStats) -> Unit)? = null

    // Every proposal substitutes the same LP point when no column or row depends on the proposal.
    override fun repeatsLinearLeaf(target: LinearObjective): Boolean = objective === target &&
        problem.numIntVars == 0 && problem.numBoolVars == 0 && problem.numRealVars > 0 &&
        encoding.independentOfCandidate

    override val refutesDiscreteLeaf: Boolean get() = true

    override fun complete(candidate: Sample, cancellation: ExecutionControl): Completion =
        openLeaf(candidate, cancellation).complete()

    override fun openCompletion(candidate: Sample, cancellation: ExecutionControl): WorkCursor<Completion>? =
        openContinuous(candidate, cancellation)

    fun openContinuous(
        candidate: Sample,
        cancellation: ExecutionControl,
        realPins: DoubleArray? = null,
    ): WorkCursor<Completion>? = if (problem.numRealVars == 0 || absCompletion != null || choiceSearch != null) null
    else openLeaf(candidate, cancellation, realPins)

    internal fun openLeaf(
        candidate: Sample,
        cancellation: ExecutionControl,
        realPins: DoubleArray? = null,
    ): WorkCursor<Completion> = WorkCursor {
        // The LP closes strict rows and the exact search encodes only relations over the reals.
        val discrete = discreteRows.decide(candidate, cancellation)
        if (discrete !is Completion.Witness) return@WorkCursor discrete
        val optimize = objective != null && objective.realCoefficientValues.any { it != 0.0 }
        if (!optimize && absCompletion != null) {
            var work = 0L
            val result = absCompletion.checkedLeaf(candidate, cancellation, context, realArithmetic) { work = it }
            return@WorkCursor choiceCompletion(candidate, result, work, Completion.Undecided()).after(discrete.work)
        }
        val encoded = encoding.modelFor(candidate, cancellation)
        var verdict: LpVerdict? = null
        val linear = if (encoded == null) Completion.Undecided(lpWorkToMoves(0.0)) else {
            val sink = LpStatsSink(LpRoute.STANDALONE)
            val real = await(leafSolver().openSolve(
                candidate, cancellation, toleranceCheck, sink = sink, realPins = realPins,
                sourceEncoding = TheoryLeafLinearEncoding(encoded),
            ))
            verdict = real.verdict
            checkedCompletion(candidate, cancellation, real, sink)
        }
        val decided = (linear is Completion.Witness && verdict != LpVerdict.FEASIBLE) || linear is Completion.Refuted
        if (!optimize || cancellation() || decided || realCosts == null || choiceSearch == null) {
            return@WorkCursor linear.after(discrete.work)
        }
        val optimization = choiceSearch.optimize(candidate, realCosts, context)
        val step = optimization.use { it.advance(cancellation) }
        val result = (step as? WorkStep.Completed)?.let {
            choiceSearch.checkedOptimum(candidate, it.value, realArithmetic)
        }
        choiceCompletion(candidate, result, optimization.work, linear).after(discrete.work)
    }

    private fun choiceCompletion(
        candidate: Sample,
        result: LeafRealResult?,
        searchWork: Long,
        linear: Completion,
    ): Completion {
        val work = lpWorkToMoves(searchWork.toDouble())
        return when {
            result == null -> linear.after(work)
            result.verdict == LpVerdict.INFEASIBLE -> Completion.Refuted(realFactors, linear.work + work)
            else -> Completion.Witness(candidate.copy(reals = result.reals, exactReals = result.exactReals),
                linear.work + work)
        }
    }

    private fun checkedCompletion(
        candidate: Sample,
        cancellation: ExecutionControl,
        real: LeafRealResult,
        sink: LpStatsSink,
    ): Completion {
        val stats = sink.snapshot()
        val pointWork = stats.scheduling.standalonePointWork.toDouble()
        val work = lpWorkToMoves(stats.standaloneWorkOps.sum + stats.componentWorkOps.sum + pointWork)
        observeLp?.invoke(real.verdict, stats)
        if (cancellation()) return Completion.Undecided(work)
        if (real.toleranceCompletion) {
            val completed = candidate.copy(reals = real.reals, exactReals = null)
            return if (toleranceCheck?.invoke(completed) == true && !cancellation()) {
                Completion.Witness(completed, work)
            } else Completion.Undecided(work)
        }
        return when {
            real.hasPoint -> Completion.Witness(candidate.copy(reals = real.reals, exactReals = real.exactReals), work)

            // The rows the proof combines are what the candidate's discrete part cannot satisfy together.
            real.verdict == LpVerdict.INFEASIBLE -> Completion.Refuted(real.refutingFactors, work)

            else -> Completion.Undecided(work)
        }
    }

    override fun close() {
        if (closed) return
        closed = true
        val retained = solver
        solver = null
        retained?.close()
    }
}
