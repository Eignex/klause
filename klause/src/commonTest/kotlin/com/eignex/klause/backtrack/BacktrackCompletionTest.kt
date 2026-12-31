package com.eignex.klause.backtrack

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertIs

// A slack of 1/1024, past the float LP's own feasibility tolerance.
internal val dyadicSlack = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(1024)))

// `factors` over real coordinates in `[lower(i), upper(i)]`, read within `dyadicSlack`.
internal fun tolerantReals(factors: Array<Factor>, lower: DoubleArray, upper: DoubleArray) = Problem(
    0, 0, emptyArray(), factors, numRealVars = lower.size, realLower = lower, realUpper = upper,
    semantics = SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
        feasibilityTolerance = dyadicSlack).resolve(),
)

// Acceptance of `source` within its tolerance, of exact points only when `exactPointsOnly`.
internal fun tolerantAcceptance(source: Problem, exactPointsOnly: Boolean = false): FiniteSourceAcceptance {
    val accepts = checkNotNull(capturedRealAcceptance(source, ExecutionControl.Never))
    return FiniteSourceAcceptance({ (!exactPointsOnly || it.exactReals != null) && accepts(it) }, true)
}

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
