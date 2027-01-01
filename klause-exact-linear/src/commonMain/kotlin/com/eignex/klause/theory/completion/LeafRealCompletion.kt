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
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.lpWorkToMoves
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.search.ResumableCandidateCompletion
import com.eignex.klause.solver.search.after
import com.eignex.klause.solver.validation.DiscreteFloatRows
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.RealOptimizationResult
import com.eignex.klause.solver.validation.RealOptimizationStep
import com.eignex.klause.solver.validation.decide
import com.eignex.klause.solver.validation.exactRealCosts
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStats
import com.eignex.klause.theory.AbsRealCompletion
import com.eignex.klause.theory.TheoryLeafLinearEncoding
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor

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
    var observeFloat: ((Sample) -> Unit)? = null

    override fun complete(candidate: Sample, cancellation: ExecutionControl): Completion =
        complete(candidate, cancellation, realPins = null)

    internal fun complete(
        candidate: Sample,
        cancellation: ExecutionControl,
        realPins: DoubleArray?,
    ): Completion {
        // The LP states a strict row as its closure and the exact search encodes only relations over the reals.
        val discrete = discreteRows.decide(candidate, cancellation)
        if (discrete !is Completion.Witness) return discrete
        val completion = completeReals(candidate, cancellation, realPins)
        return if (discrete.work == 0L) completion else completion.after(discrete.work)
    }

    private fun completeReals(
        candidate: Sample,
        cancellation: ExecutionControl,
        realPins: DoubleArray?,
    ): Completion {
        val realObjective = objective != null && objective.realCoefficientValues.any { it != 0.0 }
        if (realObjective) return optimizedCompletion(candidate, cancellation, realPins)
        return absCompletion?.let { exactSearch(it, candidate, cancellation) }
            ?: linearCompletion(candidate, cancellation, realPins)
    }

    // A candidate whose objective reads a real coordinate takes the LP optimum when the LP certifies one, as a
    // backtrack leaf does, and is otherwise minimized exactly over the choices of its real relations.
    private fun optimizedCompletion(
        candidate: Sample,
        cancellation: ExecutionControl,
        realPins: DoubleArray?,
    ): Completion {
        var verdict: LpVerdict? = null
        val linear = linearCompletion(candidate, cancellation, realPins) { verdict = it.verdict }
        val decided = (linear is Completion.Witness && verdict != LpVerdict.FEASIBLE) || linear is Completion.Refuted
        if (cancellation() || decided) return linear
        val costs = realCosts ?: return linear
        val optimization = choiceSearch?.optimize(candidate, costs, context) ?: return linear
        val step = optimization.use { it.advance(cancellation) }
        val work = linear.work + lpWorkToMoves(optimization.work.toDouble())
        // A completion the optimization does not improve on keeps the LP's point.
        val kept = (linear as? Completion.Witness)?.let { Completion.Witness(it.sample, work) }
            ?: Completion.Undecided(work)
        val result = (step as? RealOptimizationStep.Completed)?.result ?: return kept
        val reals = when (result) {
            RealOptimizationResult.Refuted -> return Completion.Refuted(realFactors, work)
            is RealOptimizationResult.Optimum -> result.reals
            is RealOptimizationResult.Unbounded -> result.reals
            is RealOptimizationResult.Undecided -> result.incumbent ?: return kept
        }
        return candidate.copy(reals = DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)
            .takeIf { verifyRealCoordinates(problem, it, realArithmetic = realArithmetic) is Verification.Accepted }
            ?.let { Completion.Witness(it, work) } ?: kept
    }

    private fun exactSearch(search: AbsRealCompletion, candidate: Sample, cancellation: ExecutionControl): Completion {
        val checked = search.complete(candidate, cancellation, solveContext = context)
        val work = lpWorkToMoves(checked.work.toDouble())
        return when (val result = checked.result) {
            is AbsRealCompletion.Result.Witness -> {
                val coordinates = DoubleArray(result.reals.size) { result.reals[it].toDouble() }
                val sample = candidate.copy(reals = coordinates, exactReals = result.reals)
                if (verifyRealCoordinates(problem, sample, realArithmetic = realArithmetic) is Verification.Accepted) {
                    Completion.Witness(sample, work)
                } else Completion.Undecided(work)
            }
            AbsRealCompletion.Result.Refuted -> Completion.Refuted(realFactors, work)
            AbsRealCompletion.Result.Undecided -> Completion.Undecided(work)
        }
    }

    // Every proposal substitutes the same LP point when no column or row depends on the proposal.
    override fun repeatsLinearLeaf(target: LinearObjective): Boolean = objective === target &&
        problem.numIntVars == 0 && problem.numBoolVars == 0 && problem.numRealVars > 0 &&
        encoding.independentOfCandidate

    override val refutesDiscreteLeaf: Boolean get() = true

    override fun openCompletion(candidate: Sample, cancellation: ExecutionControl): WorkCursor<Completion>? =
        openContinuous(candidate, cancellation)

    // Resumable LP completion for pure-continuous and mixed discrete-continuous leaves, retaining simplex state
    // across candidates and resuming across slice boundaries.
    fun openContinuous(
        candidate: Sample,
        cancellation: ExecutionControl,
        realPins: DoubleArray? = null,
    ): WorkCursor<Completion>? {
        if (problem.numRealVars == 0 || absCompletion != null || choiceSearch != null) return null
        return WorkCursor {
            val discrete = discreteRows.decide(candidate, cancellation)
            if (discrete !is Completion.Witness) return@WorkCursor discrete
            val encoded = encoding.modelFor(candidate, cancellation)
                ?: return@WorkCursor Completion.Undecided(lpWorkToMoves(0.0)).after(discrete.work)
            val sink = LpStatsSink(LpRoute.STANDALONE)
            val real = await(
                leafSolver().openSolve(
                    candidate,
                    cancellation,
                    acceptanceCheck(),
                    sourceEncoding = TheoryLeafLinearEncoding(encoded),
                    sink = sink,
                    realPins = realPins,
                ),
            )
            checkedCompletion(candidate, cancellation, real, sink).after(discrete.work)
        }
    }

    private fun linearCompletion(
        candidate: Sample,
        cancellation: ExecutionControl,
        realPins: DoubleArray? = null,
        observeLeaf: (LeafRealResult) -> Unit = {},
    ): Completion {
        val encoded = encoding.modelFor(candidate, cancellation) ?: return Completion.Undecided(lpWorkToMoves(0.0))
        val sink = LpStatsSink(LpRoute.STANDALONE)
        val real = leafSolver().solve(
            candidate,
            cancellation,
            toleranceCheck = acceptanceCheck(),
            sink = sink,
            sourceEncoding = TheoryLeafLinearEncoding(encoded),
            realPins = realPins,
        )
        observeLeaf(real)
        return checkedCompletion(candidate, cancellation, real, sink)
    }

    private fun acceptanceCheck(): ((Sample) -> Boolean)? {
        val acceptance = toleranceCheck as? FiniteSourceAcceptance
        return if (observeFloat == null) toleranceCheck else FiniteSourceAcceptance(
            { sample ->
                observeFloat?.invoke(sample)
                toleranceCheck?.invoke(sample) == true
            },
            toleranceCheck.permitsToleranceOptimum(),
            unscaledAccept = acceptance?.unscaledAccept,
        )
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
        return when (real.verdict) {
            LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.UNBOUNDED ->
                Completion.Witness(candidate.copy(reals = real.reals, exactReals = real.exactReals), work)

            // The rows the proof combines are what the candidate's discrete part cannot satisfy together.
            LpVerdict.INFEASIBLE -> Completion.Refuted(real.refutingFactors, work)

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
