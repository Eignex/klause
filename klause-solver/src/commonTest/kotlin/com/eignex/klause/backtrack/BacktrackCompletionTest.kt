package com.eignex.klause.backtrack

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.tolerantAcceptance
import com.eignex.klause.tolerantReals
import kotlin.test.Test
import kotlin.test.assertIs

class BacktrackCompletionTest {
    // `v >= 1` over `v` in `[0, bound]`.
    private fun gap(bound: Double) = tolerantReals(
        arrayOf(Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0)),
        doubleArrayOf(0.0), doubleArrayOf(bound),
    )

    // `y = abs(x)`, `x >= bound` and `y <= 0.5` over `x` in `[-1, 1]` and `y` in `[0, 2]`.
    private fun magnitude(bound: Double) = tolerantReals(
        arrayOf(
            Abs.real(0, 1),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, bound),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, 0.5),
        ),
        doubleArrayOf(-1.0, 0.0), doubleArrayOf(1.0, 2.0),
    )

    // Acceptance refuses floating points, so no leaf completes.
    private fun solve(source: Problem): SolveResult =
        BacktrackSolver.withLp(source.bake(), LpSolveContext.finite(numerical = true))
            .solve(BacktrackParams(
                randomSeed = 0L,
                toleranceCheck = tolerantAcceptance(source, exactPointsOnly = true),
            ))

    @Test
    fun `a linear leaf infeasible beyond the slack should be refuted`() {
        assertIs<SolveResult.Unsat>(solve(gap(0.99)))
    }

    @Test
    fun `an absolute value beyond the slack should be refuted`() {
        assertIs<SolveResult.Unsat>(solve(magnitude(0.6)))
    }
}
