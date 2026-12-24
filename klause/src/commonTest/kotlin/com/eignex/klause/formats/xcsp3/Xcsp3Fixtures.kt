package com.eignex.klause.formats.xcsp3

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl

// Solves with each integer variable in `pins` assumed at its value.
internal fun BakedProblem.solve(vararg pins: Pair<Int, Long>): SolveResult = BacktrackSolver(this)
    .solve(BacktrackParams(randomSeed = 0L, assumptions = Assumptions(ints = mapOf(*pins))))

// The values of the first `columns` integer variables in every solution, found without propagation.
internal fun Problem.solutions(columns: Int = numIntVars): Set<List<Long>> = BruteForceSolver(bake())
    .enumerate(BruteForceParams(randomSeed = 0L)).map { it.ints.take(columns) }.toSet()

internal fun Problem.structurallyPresolved(cancellation: ExecutionControl = ExecutionControl.Never): Problem =
    PresolvePipeline.run(
        this,
        null,
        PresolveConfig.parse("off,+structural"),
        solutionSetSensitive = true,
        cancellation = cancellation,
    ).problem
