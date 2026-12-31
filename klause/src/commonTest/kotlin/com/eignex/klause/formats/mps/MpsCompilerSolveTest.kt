package com.eignex.klause.formats.mps

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import com.eignex.klause.ir.ObjectiveSense as ObjectiveDirection

private val MpsCompiled.problem: Problem
    get() = model.bake()

class MpsCompilerSolveTest {
    @Test
    fun `a mixed integer-continuous model should solve and report the continuous value`() {
        val model = MpsModel(
            name = "m",
            sense = ObjectiveDirection.MINIMIZE,
            objective = MpsObjective("obj", intArrayOf(0), doubleArrayOf(1.0), 0.0),
            variables = listOf(
                MpsVar("x", integer = false, lower = 1.5, upper = 10.0),
                MpsVar("y", integer = true, lower = 0.0, upper = 3.0),
            ),
            constraints = listOf(
                MpsConstraint("C1", intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = null, upper = 5.0),
            ),
        )
        val compiled = model.toProblem()

        val best = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver.withLp(compiled.problem.bake()).minimize(
                compiled.objective!!.toLinearObjective(),
                BacktrackParams(randomSeed = 0L),
            ),
        )
        assertEquals(1.5, best.sample.reals[0], 1e-6)
        assertEquals(1.5, best.objective, 1e-6)
    }

    @Test
    fun `a model infeasible only in coefficients finer than a millionth should be unsat`() {
        // `1e-7·x >= 1e-7` is `x >= 1`, which the `x <= 0` row contradicts. Rounding the row onto a
        // coarser grid empties it into `0 >= 0`, and the model reads as satisfiable at x = 0.
        val model = mpsModel(
            listOf(MpsVar("x", integer = true, lower = 0.0, upper = 10.0)),
            MpsConstraint("C1", intArrayOf(0), doubleArrayOf(1e-7), lower = 1e-7, upper = null),
            MpsConstraint("C2", intArrayOf(0), doubleArrayOf(1.0), lower = null, upper = 0.0),
        )

        assertIs<SolveResult.Unsat>(BacktrackSolver(model.toProblem().problem.bake()).solve(
            BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `an infeasible continuous model should be unsat`() {
        val model = mpsModel(
            listOf(MpsVar("x", integer = false, lower = 0.0, upper = 1.0)),
            MpsConstraint("C1", intArrayOf(0), doubleArrayOf(1.0), lower = 5.0, upper = null),
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver.withLp(model.toProblem().problem.bake()).solve(
            BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `a declared empty integer domain should be unsat`() {
        val model = MpsModel(
            name = "emptyclosed",
            sense = ObjectiveDirection.MINIMIZE,
            objective = MpsObjective("obj", intArrayOf(0), doubleArrayOf(1.0), 0.0),
            variables = listOf(
                MpsVar("x", integer = true, lower = 5.0, upper = 3.0),
                MpsVar("y", integer = true, lower = 0.0, upper = 8.0),
            ),
            constraints = listOf(MpsConstraint("C1", intArrayOf(1), doubleArrayOf(1.0), lower = null, upper = 10.0)),
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver(model.toProblem().problem.bake()).solve(
            BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `an indicator on a non binary integer column should solve when its guarded row has no finite side`() {
        val text = """
            NAME          indinf
            ROWS
             N  OBJ
             L  C1
            COLUMNS
                M0        'MARKER'                 'INTORG'
                Y         OBJ       1
                X         C1        1
                M1        'MARKER'                 'INTEND'
            RHS
                RHS1      C1        1e30
            BOUNDS
             UI BND       Y         5
             UI BND       X         5
            INDICATORS
             IF C1        Y         1
            ENDATA
        """.trimIndent()
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        for (overrides in listOf(SemanticOverrides(), exact)) {
            val compiled = Mps.parse(text, overrides).toProblem(semanticOverrides = overrides)
            assertIs<SolveResult.Sat>(
                BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
            )
        }
    }

    @Test
    fun `mixed integer unbounded model with decimal coefficients should report unbounded`() {
        val model = MpsModel(
            name = "unbounded_mixed_decimal",
            sense = ObjectiveDirection.MINIMIZE,
            objective = MpsObjective("obj", intArrayOf(1), doubleArrayOf(1.0), 0.0),
            variables = listOf(
                MpsVar("x", integer = true, lower = -2.0, upper = null),
                MpsVar("y", integer = true, lower = null, upper = -1.0),
                MpsVar("r", integer = false, lower = -1.0, upper = null),
                MpsVar("s", integer = false, lower = null, upper = null),
            ),
            constraints = listOf(
                MpsConstraint("C1", intArrayOf(0, 2), doubleArrayOf(1.0, 1.7), lower = 0.0, upper = 0.0),
                MpsConstraint("C2", intArrayOf(1, 0), doubleArrayOf(1.0, -35.0), lower = null, upper = 0.0),
                MpsConstraint("C3", intArrayOf(0, 1, 3), doubleArrayOf(-1.0, 1.0, 1.0), lower = -1.0, upper = null),
                MpsConstraint("C4", intArrayOf(1, 2, 3), doubleArrayOf(1.0, 1.0, -1.8), lower = null, upper = 0.0),
            ),
        )
        val compiled = model.toProblem()
        val request = OpenTheoryRequest(
            compiled.model,
            compiled.objective?.toLinearObjective(),
            maximize = compiled.maximize,
        )
        val result = assertIs<OpenTheoryExecution.Optimize>(
            OpenTheoryPipeline.execute(request, TheoryParams(openWorkLimit = 100_000L)),
        ).result

        assertIs<OpenTheoryOptimum.Unbounded>(result)
    }

    @Test
    fun `all integer unbounded model with decimal coefficients should report unbounded`() {
        val model = MpsModel(
            name = "unbounded_int_decimal",
            sense = ObjectiveDirection.MAXIMIZE,
            objective = MpsObjective("obj", intArrayOf(2), doubleArrayOf(1.0), 0.0),
            variables = listOf(
                MpsVar("v0", integer = true, lower = 0.0, upper = null),
                MpsVar("v1", integer = true, lower = 0.0, upper = 2.0),
                MpsVar("v2", integer = true, lower = 0.0, upper = null),
            ),
            constraints = listOf(
                MpsConstraint("C1", intArrayOf(2, 0, 1), doubleArrayOf(1.0, -1.0, -19.0), lower = null, upper = 0.0),
                MpsConstraint("C2", intArrayOf(2), doubleArrayOf(-0.3), lower = null, upper = -1.0),
                MpsConstraint("C3", intArrayOf(0, 1), doubleArrayOf(1.0, -1.2), lower = 0.0, upper = null),
            ),
        )
        val compiled = model.toProblem()
        val request = OpenTheoryRequest(
            compiled.model,
            compiled.objective?.toLinearObjective(),
            maximize = compiled.maximize,
        )
        val result = assertIs<OpenTheoryExecution.Optimize>(
            OpenTheoryPipeline.execute(request, TheoryParams(openWorkLimit = 100_000L)),
        ).result

        assertIs<OpenTheoryOptimum.Unbounded>(result)
    }
}
