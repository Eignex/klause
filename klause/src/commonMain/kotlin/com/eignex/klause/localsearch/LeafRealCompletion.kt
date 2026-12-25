package com.eignex.klause.localsearch

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.LeafRealResult
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.lp.relaxation.leafRealFeasibility
import com.eignex.klause.lp.relaxation.provesUnbounded
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.selectedFactorProjections
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.validation.DiscreteFloatRows
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.RealOptimizationResult
import com.eignex.klause.solver.validation.RealOptimizationStep
import com.eignex.klause.solver.validation.exactRealCosts
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.theory.AbsRealCompletion
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.ceil

// A completion, whether its point attains the least objective over every completion of its discrete point, and the ray
// along which that objective descends without limit. A refutation settles the discrete point on its own.
internal class CompletedLeaf(
    val completion: Completion,
    val attained: Boolean = false,
    val direction: List<BigFraction>? = null,
) {
    // Whether another completion of the discrete point could still exist or score lower.
    val open: Boolean get() = when (completion) {
        is Completion.Witness -> !attained && direction == null
        is Completion.Refuted -> false
        is Completion.Undecided -> true
    }
}

// Completes a local-search candidate the way a backtrack leaf is completed: pin every Boolean and integer column
// and solve the residual LP over the continuous columns. The candidate's own continuous values are only guesses.
// An exact point is a witness outright; a tolerance-only point only when toleranceCheck accepts it. A solve that
// cancellation cuts short decides nothing. Under a tolerance the float LP decides the candidate alone: the exact
// searches over the choices of the real relations run only where acceptance reads the source exactly.
internal class LeafRealCompletion(
    private val problem: Problem,
    private val objective: LinearObjective?,
    private val toleranceCheck: ((Sample) -> Boolean)?,
    numericalLp: Boolean = problem.semantics.relaxesFeasibility,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    private val context: LpSolveContext = LpSolveContext.forProblem(problem, numericalLp, tuning = lpEngineTuning)
        .copy(sparsePointRecovery = !toleranceCheck.permitsToleranceOptimum()),
    private val encoders: PreparedFactorProjections = problem.selectedFactorProjections(),
    // Whether the exact search also completes candidates whose LP can leave a choice of the source undecided, for a
    // caller that needs every candidate settled rather than some of them quickly.
    settlesChoices: Boolean = false,
) : CandidateCompletion, AutoCloseable {
    constructor(problem: Problem, objective: LinearObjective?) : this(problem, objective, null)

    private val encoding = LinearCompletionEncoding(encoders)
    private val discreteRows = DiscreteFloatRows(problem)
    private val exactChoices = !context.numericalDeductions && !toleranceCheck.permitsToleranceOptimum()
    private val completesByChoice = problem.factors.any {
        (it is Abs && it.isReal) || (it is ArrayMinMax && it.isReal && it.leafEnforced)
    } || (settlesChoices && problem.statesRealChoices())
    private val absCompletion = if (exactChoices && completesByChoice) AbsRealCompletion(problem, encoders) else null
    private val realFactors = problem.factors.indices.filter { problem.factors[it].variables.reals.isNotEmpty() }
        .toIntArray()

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
        completeLeaf(candidate, cancellation).completion

    // The completion of candidate, and what it settles about every other completion of the same discrete point.
    fun completeLeaf(candidate: Sample, cancellation: ExecutionControl): CompletedLeaf {
        // The LP states a strict row as its closure and the exact search encodes only relations over the reals.
        val discrete = discreteRows.decide(candidate, cancellation)
        if (discrete !is Completion.Witness) return CompletedLeaf(discrete)
        val leaf = completeReals(candidate, cancellation)
        return if (discrete.work == 0L) leaf
        else CompletedLeaf(leaf.completion.after(discrete.work), leaf.attained, leaf.direction)
    }

    private fun completeReals(candidate: Sample, cancellation: ExecutionControl): CompletedLeaf {
        val realObjective = objective != null && objective.realCoefficientValues.any { it != 0.0 }
        if (realObjective) return optimizedCompletion(candidate, cancellation)
        val completion = absCompletion?.let { exactSearch(it, candidate, cancellation) }
            ?: linearCompletion(candidate, cancellation)
        return CompletedLeaf(completion, attained = completion is Completion.Witness)
    }

    // A candidate whose objective reads a real coordinate takes the LP optimum when the LP certifies one, as a
    // backtrack leaf does, and is otherwise minimized exactly over the choices of its real relations.
    private fun optimizedCompletion(candidate: Sample, cancellation: ExecutionControl): CompletedLeaf {
        var leaf: LeafRealResult? = null
        val linear = linearCompletion(candidate, cancellation) { leaf = it }
        val decided = (linear is Completion.Witness && leaf?.verdict != LpVerdict.FEASIBLE) ||
            linear is Completion.Refuted
        val linearLeaf = CompletedLeaf(
            linear,
            attained = linear is Completion.Witness &&
                (leaf?.verdict == LpVerdict.ATTAINED_OPTIMUM || leaf?.verdict == LpVerdict.TOLERANCE_OPTIMUM),
            direction = leaf?.direction?.takeIf {
                linear is Completion.Witness && leaf?.verdict == LpVerdict.UNBOUNDED
            },
        )
        if (cancellation() || decided) return linearLeaf
        val costs = realCosts ?: return linearLeaf
        val optimization = choiceSearch?.optimize(candidate, costs, context) ?: return linearLeaf
        val step = optimization.use { it.advance(cancellation) }
        val work = linear.work + movesFor(optimization.work.toDouble())
        // A completion the optimization does not improve on keeps the LP's point.
        val kept = CompletedLeaf(
            (linear as? Completion.Witness)?.let { Completion.Witness(it.sample, work) } ?: Completion.Undecided(work),
        )
        val result = (step as? RealOptimizationStep.Completed)?.result ?: return kept
        fun witness(reals: List<BigFraction>): Completion.Witness? =
            candidate.copy(reals = DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)
                .takeIf { verifyRealCoordinates(problem, it) is Verification.Accepted }
                ?.let { Completion.Witness(it, work) }
        return when (result) {
            RealOptimizationResult.Refuted -> CompletedLeaf(Completion.Refuted(realFactors, work))
            is RealOptimizationResult.Optimum ->
                witness(result.reals)?.let { CompletedLeaf(it, attained = true) } ?: kept
            is RealOptimizationResult.Unbounded -> witness(result.reals)?.let { point ->
                CompletedLeaf(point, direction = result.direction.takeIf {
                    problem.provesUnbounded(checkNotNull(objective), point.sample, it)
                })
            } ?: kept
            is RealOptimizationResult.Undecided ->
                result.incumbent?.let(::witness)?.let { CompletedLeaf(it) } ?: kept
        }
    }

    private fun exactSearch(search: AbsRealCompletion, candidate: Sample, cancellation: ExecutionControl): Completion {
        val checked = search.complete(candidate, cancellation, solveContext = context)
        val work = movesFor(checked.work.toDouble())
        return when (val result = checked.result) {
            is AbsRealCompletion.Result.Witness -> {
                val coordinates = DoubleArray(result.reals.size) { result.reals[it].toDouble() }
                val sample = candidate.copy(reals = coordinates, exactReals = result.reals)
                if (verifyRealCoordinates(problem, sample) is Verification.Accepted) Completion.Witness(sample, work)
                else Completion.Undecided(work)
            }
            AbsRealCompletion.Result.Refuted -> Completion.Refuted(realFactors, work)
            AbsRealCompletion.Result.Undecided -> Completion.Undecided(work)
        }
    }

    private fun linearCompletion(
        candidate: Sample,
        cancellation: ExecutionControl,
        observeLeaf: (LeafRealResult) -> Unit = {},
    ): Completion {
        val encoded = encoding.modelFor(candidate, cancellation) ?: return Completion.Undecided(movesFor(0.0))
        val sink = LpStatsSink(LpRoute.STANDALONE)
        val check = if (observeFloat == null) toleranceCheck else FiniteSourceAcceptance(
            { sample ->
                observeFloat?.invoke(sample)
                toleranceCheck?.invoke(sample) == true
            },
            toleranceCheck.permitsToleranceOptimum(),
            leafToleranceModel = (toleranceCheck as? FiniteSourceAcceptance)?.leafToleranceModel,
        )
        val real = leafRealFeasibility(
            problem,
            objective,
            candidate,
            cancellation,
            sink = sink,
            context = context,
            toleranceCheck = check,
            encoders = encoders,
            sourceEncoding = encoded,
        )
        val stats = sink.snapshot()
        val pointWork = stats.scheduling.standalonePointWork.toDouble()
        val work = movesFor(stats.standaloneWorkOps.sum + stats.componentWorkOps.sum + pointWork)
        observeLp?.invoke(real.verdict, stats)
        observeLeaf(real)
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

    override fun close() = Unit

    companion object {
        // LP work in local-search moves, at the rates a portfolio weighs a node by: LP work per node, and moves per
        // node. Rounded up, so a completion is never free.
        fun movesFor(lpWork: Double): Long =
            ceil(lpWork / LP_WORK_PER_NODE * LS_INSTRUCTIONS_PER_WORK).toLong().coerceAtLeast(1L)
    }
}
