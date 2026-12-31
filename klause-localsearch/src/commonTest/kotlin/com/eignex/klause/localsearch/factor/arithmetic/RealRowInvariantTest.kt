package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class RealRowInvariantTest {
    // A floating row over the leading integer and Boolean columns, without a real column.
    private fun discreteRow(
        op: LinearOp,
        bound: Double,
        intCoeffs: DoubleArray = doubleArrayOf(),
        boolCoeffs: DoubleArray = doubleArrayOf(),
    ) = Linear.real(
        IntArray(intCoeffs.size) { it }, intCoeffs, intArrayOf(), doubleArrayOf(), op, bound,
        boolLits = IntArray(boolCoeffs.size) { Lit.make(it, true) }, boolCoeffs = boolCoeffs,
    )

    private fun solveFrom(initial: Sample, problem: Problem, maxFlips: Long = 100) =
        LocalSearchSolver(problem.bake())
            .solve(LocalSearchParams(initialAssignment = initial, maxFlips = maxFlips, randomSeed = 1))

    @Test
    fun `a large row coefficient cannot hide an absolute residual from local search`() {
        val row = Linear.real(
            intArrayOf(),
            doubleArrayOf(),
            intArrayOf(0),
            doubleArrayOf(1_000_000.0),
            LinearOp.EQ,
            0.0,
        )
        val state = LocalSearchState(LocalSearchModel.open(realProblem(row)), Random(1))
        state.assignment.setReal(0, 1e-10)

        state.recompute()

        assertTrue(state.cost > 0L)
    }

    @Test
    fun `overflowing mixed product should never receive zero numerical violation`() {
        val source = realProblem(
            Product.mixed(0, 0, 1),
            intDomains = arrayOf(IntDomain(2, 2)),
            realLower = doubleArrayOf(1.0, 1.0),
            realUpper = doubleArrayOf(Double.MAX_VALUE, 1.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignment.setInt(0, 2)
        state.assignment.setReal(0, Double.MAX_VALUE)
        state.assignment.setReal(1, 1.0)

        state.recompute()

        assertTrue(state.cost > 0)
    }

    @Test
    fun `discrete only boolean float row rejects slightly violated initial assignment`() {
        val row = discreteRow(LinearOp.LE, 1.0, boolCoeffs = doubleArrayOf(1.0000000001))
        val repairable = Problem(1, 0, emptyArray(), arrayOf(row))
        val initial = Sample(booleanArrayOf(true), longArrayOf())

        val repaired = solveFrom(initial, repairable)
        val sat = assertIs<SolveResult.Sat>(repaired)
        assertFalse(sat.assignment.boolValue(0))

        val forced = Problem(1, 0, emptyArray(), arrayOf(row, Clause(intArrayOf(Lit.make(0, true)))))
        val forcedResult = solveFrom(initial, forced)
        assertIs<SolveResult.Unknown>(forcedResult)
    }

    @Test
    fun `discrete only integer float row rejects slightly violated initial assignment`() {
        val row = discreteRow(LinearOp.LE, 1.0, intCoeffs = doubleArrayOf(1.0000000001))
        val source = Problem(0, 1, arrayOf(IntDomain(0, 1)), arrayOf(row))
        val initial = Sample(booleanArrayOf(), longArrayOf(1L))

        val result = solveFrom(initial, source)
        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals(0L, sat.assignment.intValue(0))
    }

    @Test
    fun `discrete only float row preserves tiny residual across compensated sum`() {
        val row = discreteRow(LinearOp.LE, 1.0, boolCoeffs = doubleArrayOf(1.0, 1e-17))
        val source = Problem(2, 0, emptyArray(), arrayOf(row))
        val state = LocalSearchState(LocalSearchModel.of(source.bake()), Random(1))
        state.assignment.setBool(0, true)
        state.assignment.setBool(1, true)
        state.recompute()
        assertTrue(state.cost > 0)

        state.assignment.setBool(1, false)
        state.recompute()
        assertEquals(0, state.cost)
    }

    @Test
    fun `discrete only float row certifies cancelled sum before publishing witness`() {
        val hi = 18014398509481984.0 // 2^54
        val tiny = 1.0 / hi // 2^-54
        val row = discreteRow(LinearOp.EQ, 0.0, boolCoeffs = doubleArrayOf(hi, 1.0, tiny, -hi, -1.0))
        val initial = Sample(BooleanArray(5) { true }, longArrayOf())
        val forced = boolProblem(
            5,
            *Array<Factor>(6) { idx ->
                if (idx == 0) row else Clause(intArrayOf(Lit.make(idx - 1, true)))
            },
        )
        val forcedResult = solveFrom(initial, forced, maxFlips = 50)
        assertIs<SolveResult.Unknown>(forcedResult)

        val unforced = Problem(5, 0, emptyArray(), arrayOf(row))
        val solved = solveFrom(initial, unforced, maxFlips = 500)
        val sat = assertIs<SolveResult.Sat>(solved)
        assertFalse((0 until 5).all { sat.assignment.boolValue(it) })
    }

    @Test
    fun `discrete only float row certifies wide integer past double precision`() {
        val bound = 9007199254740992.0 // 2^53
        val above = 9007199254740993L // 2^53 + 1
        val row = discreteRow(LinearOp.LE, bound, intCoeffs = doubleArrayOf(1.0))
        val forced = Problem(0, 1, arrayOf(IntDomain(above, above)), arrayOf(row))
        val initial = Sample(booleanArrayOf(), longArrayOf(above))
        val result = solveFrom(initial, forced, maxFlips = 50)
        assertIs<SolveResult.Unknown>(result)
    }

    @Test
    fun `overflowing float row should remain violated when soft cap is zero`() {
        val row = Linear.real(
            intArrayOf(),
            doubleArrayOf(),
            intArrayOf(0, 1),
            doubleArrayOf(1.0, 1.0),
            LinearOp.EQ,
            0.0,
        )
        val source = realProblem(
            row,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(Double.MAX_VALUE, Double.MAX_VALUE),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.violationSoftCap = 0
        state.assignment.setReal(0, Double.MAX_VALUE)
        state.assignment.setReal(1, Double.MAX_VALUE)

        state.recompute()

        assertTrue(state.factors[0].isViolated(state, 0))
        assertTrue(state.cost > 0L)
    }
}
