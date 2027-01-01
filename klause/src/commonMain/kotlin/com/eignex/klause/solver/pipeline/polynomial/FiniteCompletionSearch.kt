package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSession
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.LpContinuousLocalSupport
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.alns.BacktrackRepair
import com.eignex.klause.portfolio.LocalSearchArm
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.presolve.PresolveClauseEliminator
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random

// The searches over the finite part of a theory model whose open part `completion` decides. `local` gives the
// controls of a local search and `repair` those of the backtracking repair inside it.
internal class FiniteCompletionSearch(
    private val finite: BakedProblem,
    private val completion: CandidateCompletion,
    private val tuning: EngineTuning,
    private val local: () -> LocalSearchParams,
    private val repair: (LocalSearchParams) -> BacktrackParams,
) {
    // Feasibility alone gives a neighbourhood nothing to improve, so it follows the sum of the integers.
    private val probe = LinearObjective(intCoefficients = LongArray(finite.numIntVars) { 1L })

    // The theory routes decide exact semantics, so their LP deductions are certified exactly.
    fun backtrack() = BacktrackSolver.withLp(
        finite, LpSolveContext.Production.copy(tuning = tuning.lpEngine), tuning = tuning.backtrack,
        clauseEliminator = PresolveClauseEliminator, realArithmetic = ::TranscendentalArithmetic,
    )

    fun localSearch(optimizing: Boolean = false, arm: LocalSearchArm? = null): LocalSearchSolver =
        (arm?.let(LocalSearchCatalog::recipe) ?: LocalSearchCatalog.leadRecipe(finite, optimizing))
            .solver(finite, completion, tuning.localSearch, LpContinuousLocalSupport)

    fun slice(stop: ExecutionControl, instructions: Long?): LocalSearchParams =
        local().let { it.copy(cancellation = it.cancellation or stop).withinInstructions(instructions) }

    fun neighborhood(slot: PortfolioWorkerSlot, iterations: Int, backtracks: Boolean = true): Alns {
        val inner = localSearch()
        return neighborhood(inner, slot.own(inner.session()), local(), iterations, backtracks)
    }

    fun openWitness(slot: PortfolioWorkerSlot): () -> ResumableSolve {
        val driver = neighborhood(slot, WITNESS_ITERATIONS)
        val params = local()
        return { PolynomialAlnsSolve(driver.resumable(probe, params)) }
    }

    fun minimize(
        objective: LinearObjective,
        stop: ExecutionControl,
        instructions: Long?,
        iterations: Int,
    ): MinimizeResult {
        val inner = localSearch()
        val params = slice(stop, instructions)
        return inner.session().use { neighborhood(inner, it, params, iterations).minimize(objective, params) }
    }

    fun witness(stop: ExecutionControl, instructions: Long?): SolveResult {
        val result = minimize(probe, stop, instructions, WITNESS_ITERATIONS)
        return result.assignment?.let { SolveResult.Sat(it, result.stats) } ?: SolveResult.Unknown(
            (result as? MinimizeResult.Unknown)?.reason ?: TerminationReason.BudgetExhausted, result.stats,
        )
    }

    private fun neighborhood(
        inner: LocalSearchSolver,
        session: LocalSearchSession,
        params: LocalSearchParams,
        iterations: Int,
        backtracks: Boolean = true,
    ) = Alns(
        inner, session = session,
        backtrack = if (backtracks) backtrack() else null,
        backtrackParams = repair(params),
        repairOperators = BacktrackRepair.Defaults,
        maxIterations = iterations,
        rng = Random(params.randomSeed ?: 0),
    )
}

// The completion of a candidate that its finite factors already settle, null when the theory has to decide it.
internal fun FinitePointCheck.settled(
    candidate: Sample,
    stop: ExecutionControl,
    assumptions: Assumptions,
): Completion? = when (check(Candidate(candidate, Unit), stop, assumptions)) {
    is Verification.Rejected -> Completion.Refuted(work = 1)
    is Verification.Indeterminate -> Completion.Undecided(work = 1)
    is Verification.Accepted -> null
}
