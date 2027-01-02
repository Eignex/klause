package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.lp.bounding.withExactLp
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult

internal fun FlatZincProgram.solve(randomSeed: Long = 0L): SolveResult =
    (if (problem.semantics.effective.feasibilityTolerance?.isExact != false) {
        BacktrackSolver.withExactLp(problem.bake())
    } else {
        BacktrackSolver.withLp(problem.bake())
    }).solve(BacktrackParams(randomSeed = randomSeed))

internal fun solveFlatZinc(source: String, exactFloats: Boolean = false): SolveResult =
    parseFlatZinc(source, exactFloats = exactFloats).solve()
