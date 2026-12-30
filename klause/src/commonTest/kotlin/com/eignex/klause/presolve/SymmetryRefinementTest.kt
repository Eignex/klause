package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.intProblem
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.intdomain.RunsDomain
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SymmetryRefinementTest {
    @Test
    fun `symmetry refinement should handle a hundred million interior gap without exhausting memory`() {
        val wideGap = RunsDomain(0L, 200_000_000L, longArrayOf(0L, 5L, 100_000_000L, 200_000_000L))
        val problem = intProblem(
            arrayOf(wideGap, wideGap),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10L),
        ).bake()

        val presolved = Presolver.run(problem, symConfig)
        val solved = BacktrackSolver(presolved.problem).solve(BacktrackParams(randomSeed = 0L))

        assertTrue(presolved.passesFired.isNotEmpty())
        val sat = assertIs<SolveResult.Sat>(solved)
        val lifted = presolved.reconstruct(sat.assignment)
        assertTrue(lifted.ints[0] <= lifted.ints[1])
        assertTrue(lifted.ints[0] + lifted.ints[1] <= 10L)
    }

    @Test
    fun `presolve and backtrack should solve an xcsp3 model with a wide interior domain gap`() {
        val xml = """
            <instance format="XCSP3" type="CSP">
              <variables>
                <var id="x">-300000000..300000000</var>
                <var id="y">0..5 100000000..200000000</var>
                <var id="z">0..9</var>
              </variables>
              <constraints>
                <intension>eq(y,abs(x))</intension>
                <intension>ne(add(x,z),7)</intension>
              </constraints>
            </instance>
        """.trimIndent()
        val parsed = Xcsp3.parse(xml, settings = ProblemSettings())

        val presolved = Presolver.run(parsed.problem.bake())
        val solved = BacktrackSolver(presolved.problem).solve(BacktrackParams(randomSeed = 0L))

        val sat = assertIs<SolveResult.Sat>(solved)
        val lifted = presolved.reconstruct(sat.assignment)
        val x = lifted.ints[parsed.intVarNames.getValue("x")]
        val y = lifted.ints[parsed.intVarNames.getValue("y")]
        val z = lifted.ints[parsed.intVarNames.getValue("z")]
        assertEquals(abs(x), y)
        assertTrue(x + z != 7L)
        assertTrue(y in 0L..5L || y in 100_000_000L..200_000_000L)
    }

    @Test
    fun `symmetry refinement should distinguish wide gap domains with different run endpoints`() {
        val left = RunsDomain(0L, 200_000_000L, longArrayOf(0L, 5L, 100_000_000L, 200_000_000L))
        val right = RunsDomain(0L, 200_000_000L, longArrayOf(0L, 6L, 100_000_000L, 200_000_000L))
        val problem = intProblem(
            arrayOf(left, right),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10L),
        ).bake()

        val presolved = Presolver.run(problem, symConfig)

        assertTrue(presolved.passesFired.isEmpty())
    }

    @Test
    fun `symmetry seed construction should stop cleanly when domain runs exceed budget or cancellation`() {
        val runCount = 500
        val runs = LongArray(runCount * 2) { index ->
            val run = index / 2
            if (index % 2 == 0) run * 10L else run * 10L + 1L
        }
        val manyRuns = RunsDomain(runs.first(), runs.last(), runs)
        val problem = intProblem(
            arrayOf(manyRuns, manyRuns),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 100L),
        ).bake()

        val budgetedMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val budget = PresolveBudget(100L)
        val budgeted = SymmetryBreaking.breakOnMatrix(
            budgetedMatrix,
            budgetedMatrix.newCursor(),
            isFinite = true,
            control = budget.orSpent(ExecutionControl.Never),
        )
        assertFalse(budgeted.changed)
        assertTrue(budgeted.interrupted)
        assertTrue(budget.spent() <= 100L)

        val cancelledMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        var polls = 0
        val cancelled = SymmetryBreaking.breakOnMatrix(
            cancelledMatrix,
            cancelledMatrix.newCursor(),
            isFinite = true,
            control = ExecutionControl(Cancellation { ++polls >= 3 }),
        )
        assertFalse(cancelled.changed)
        assertTrue(cancelled.interrupted)
    }
}
