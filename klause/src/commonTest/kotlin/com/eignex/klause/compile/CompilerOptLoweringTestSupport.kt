package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample

internal fun solveUnder(
    baked: BakedProblem,
    ints: Map<Int, Long> = emptyMap(),
    bools: Map<Int, Boolean> = emptyMap(),
): SolveResult = BacktrackSolver(baked).solve(
    BacktrackParams(randomSeed = 0L, assumptions = Assumptions(ints = ints, bools = bools)),
)

internal fun Problem.solveBt(): SolveResult = BacktrackSolver(bake()).solve(BacktrackParams(randomSeed = 0L))

internal fun Problem.enumerateBt(): List<Sample> =
    BacktrackSolver(bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
