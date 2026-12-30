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
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SymmetryRefinementTest {
    private fun multiRunDomain(runCount: Int): RunsDomain {
        val runs = LongArray(runCount * 2) { index ->
            val run = index / 2
            if (index % 2 == 0) run * 10L else run * 10L + 1L
        }
        return RunsDomain(runs.first(), runs.last(), runs)
    }

    @Test
    fun `symmetry refinement should handle a hundred million interior gap without exhausting memory`() {
        val wideGap = RunsDomain(0L, 200_000_000L, longArrayOf(0L, 5L, 100_000_000L, 200_000_000L))
        val problem = intProblem(
            arrayOf(wideGap, wideGap),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, 7),
        ).bake()
        assertEquals(wideGap, problem.rootIntDomain(0))
        assertEquals(wideGap, problem.rootIntDomain(1))

        val presolved = Presolver.run(problem, symConfig)
        val solved = BacktrackSolver(presolved.problem).solve(BacktrackParams(randomSeed = 0L))

        assertTrue(presolved.passesFired.isNotEmpty())
        val sat = assertIs<SolveResult.Sat>(solved)
        val lifted = presolved.reconstruct(sat.assignment)
        assertTrue(lifted.ints[0] <= lifted.ints[1])
        assertTrue(lifted.ints[0] + lifted.ints[1] != 7L)
        assertTrue(lifted.ints[0] in wideGap)
        assertTrue(lifted.ints[1] in wideGap)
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

        val presolved = Presolver.run(parsed.problem.bake(), PresolveConfig.DEFAULT)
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
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, 7),
        ).bake()
        assertEquals(left, problem.rootIntDomain(0))
        assertEquals(right, problem.rootIntDomain(1))

        val presolved = Presolver.run(problem, symConfig)

        assertTrue(presolved.passesFired.isEmpty())
    }

    @Test
    fun `symmetry seed construction should stop cleanly when domain runs exceed budget`() {
        val manyRuns = multiRunDomain(500)
        val problem = intProblem(
            arrayOf(manyRuns, manyRuns),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, 7),
        ).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val columns = SymmetryColumns(matrix)
        val held = columns.held(emptySet(), emptySet(), emptySet())
        val budget = PresolveBudget(100L)

        val seeds = PresolveScan(budget.orSpent(ExecutionControl.Never)).use { columns.seeds(held, it) }

        assertNull(seeds)
        assertTrue(budget.spent() <= 100L)
    }

    @Test
    fun `symmetry seed construction should stop cleanly when cancelled during domain run walk`() {
        val manyRuns = multiRunDomain(500)
        val problem = intProblem(
            arrayOf(manyRuns, manyRuns),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, 7),
        ).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val columns = SymmetryColumns(matrix)
        val held = columns.held(emptySet(), emptySet(), emptySet())
        var polls = 0
        val control = ExecutionControl(Cancellation { ++polls >= 4 })

        val seeds = PresolveScan(control).use { columns.seeds(held, it) }

        assertNull(seeds)
    }
}
