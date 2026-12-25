package com.eignex.klause.brute

import com.eignex.klause.engine.Optimizer
import com.eignex.klause.engine.SolverParams
import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.Objective
import kotlin.random.Random

internal class BruteForceParams : SolverParams

// Visits every assignment of a small model over Booleans and integers, as a reference for the real engines.
internal class BruteForceSolver(override val problem: BakedProblem) : Optimizer<BruteForceParams> {
    init {
        require(problem.numRealVars == 0) { "real variables cannot be enumerated" }
    }

    override fun solve(params: BruteForceParams): SolveResult =
        (enumerate(params).firstOrNull()?.let { SolveResult.Sat(it) } ?: SolveResult.Unsat())
            .withSourceSemantics(problem.semantics)

    override fun minimize(objective: Objective, params: BruteForceParams): MinimizeResult =
        (enumerate(params).minByOrNull { objective.evaluate(it) }
            ?.let { MinimizeResult.Optimal(it, objective.evaluate(it)) } ?: MinimizeResult.Infeasible())
            .withSourceSemantics(problem.semantics)

    override fun samples(params: BruteForceParams): Sequence<Sample> =
        generateSequence { enumerate(params).firstOrNull() }

    override fun enumerate(params: BruteForceParams): Sequence<Sample> = sequence {
        val state = LocalSearchState(problem, Random(0))
        val digits = IntArray(problem.numBoolVars + problem.numIntVars)
        for (variable in digits.indices) assign(state, variable, 0)
        var advanced = true
        while (advanced) {
            state.recompute()
            if (state.cost == 0L) yield(state.assignment.snapshot())
            // Count up like an odometer whose lowest variable turns fastest.
            advanced = digits.indices.any { variable ->
                digits[variable] = if (digits[variable] + 1L < choices(variable)) digits[variable] + 1 else 0
                assign(state, variable, digits[variable])
                digits[variable] != 0
            }
        }
    }

    private fun choices(variable: Int): Long =
        if (variable < problem.numBoolVars) 2L else problem.rootIntDomain(variable - problem.numBoolVars).valueCount

    private fun assign(state: LocalSearchState, variable: Int, digit: Int) {
        val integer = variable - problem.numBoolVars
        if (integer < 0) state.assignment.setBool(variable, digit == 1)
        else state.assignment.setInt(integer, problem.rootIntDomain(integer).values.valueAt(digit))
    }
}
