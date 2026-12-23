package com.eignex.klause.factor.arithmetic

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
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.SolveResult
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class RealRowInvariantTest {
    @Test
    fun `overflowing mixed product should never receive zero numerical violation`() {
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(2, 2)),
            arrayOf(Product.mixed(0, 0, 1)),
            numRealVars = 2,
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
        val row = Linear.real(
            intVars = intArrayOf(),
            intCoeffs = doubleArrayOf(),
            realVars = intArrayOf(),
            realCoeffs = doubleArrayOf(),
            op = LinearOp.LE,
            bound = 1.0,
            boolLits = intArrayOf(Lit.make(0, true)),
            boolCoeffs = doubleArrayOf(1.0000000001),
        )
        val repairable = Problem(1, 0, emptyArray(), arrayOf(row))
        val initial = Sample(booleanArrayOf(true), longArrayOf())

        val repaired = LocalSearchSolver(repairable.bake()).solve(
            LocalSearchParams(initialAssignment = initial, maxFlips = 100, randomSeed = 1),
        )
        val sat = assertIs<SolveResult.Sat>(repaired)
        assertFalse(sat.assignment.boolValue(0))

        val forced = Problem(1, 0, emptyArray(), arrayOf(row, Clause(intArrayOf(Lit.make(0, true)))))
        val forcedResult = LocalSearchSolver(forced.bake()).solve(
            LocalSearchParams(initialAssignment = initial, maxFlips = 100, randomSeed = 1),
        )
        assertIs<SolveResult.Unknown>(forcedResult)
    }

    @Test
    fun `discrete only integer float row rejects slightly violated initial assignment`() {
        val row = Linear.real(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(1.0000000001),
            realVars = intArrayOf(),
            realCoeffs = doubleArrayOf(),
            op = LinearOp.LE,
            bound = 1.0,
        )
        val source = Problem(0, 1, arrayOf(IntDomain(0, 1)), arrayOf(row))
        val initial = Sample(booleanArrayOf(), longArrayOf(1L))

        val result = LocalSearchSolver(source.bake()).solve(
            LocalSearchParams(initialAssignment = initial, maxFlips = 100, randomSeed = 1),
        )
        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals(0L, sat.assignment.intValue(0))
    }

    @Test
    fun `discrete only float row preserves tiny residual across compensated sum`() {
        val row = Linear.real(
            intVars = intArrayOf(),
            intCoeffs = doubleArrayOf(),
            realVars = intArrayOf(),
            realCoeffs = doubleArrayOf(),
            op = LinearOp.LE,
            bound = 1.0,
            boolLits = intArrayOf(Lit.make(0, true), Lit.make(1, true)),
            boolCoeffs = doubleArrayOf(1.0, 1e-17),
        )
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
        val row = Linear.real(
            intVars = intArrayOf(),
            intCoeffs = doubleArrayOf(),
            realVars = intArrayOf(),
            realCoeffs = doubleArrayOf(),
            op = LinearOp.EQ,
            bound = 0.0,
            boolLits = IntArray(5) { Lit.make(it, true) },
            boolCoeffs = doubleArrayOf(hi, 1.0, tiny, -hi, -1.0),
        )
        val initial = Sample(BooleanArray(5) { true }, longArrayOf())
        val forced = Problem(
            5,
            0,
            emptyArray(),
            Array<Factor>(6) { idx ->
                if (idx == 0) row else Clause(intArrayOf(Lit.make(idx - 1, true)))
            },
        )
        val forcedResult = LocalSearchSolver(forced.bake()).solve(
            LocalSearchParams(initialAssignment = initial, maxFlips = 50, randomSeed = 1),
        )
        assertIs<SolveResult.Unknown>(forcedResult)

        val unforced = Problem(5, 0, emptyArray(), arrayOf(row))
        val solved = LocalSearchSolver(unforced.bake()).solve(
            LocalSearchParams(initialAssignment = initial, maxFlips = 500, randomSeed = 1),
        )
        val sat = assertIs<SolveResult.Sat>(solved)
        assertFalse((0 until 5).all { sat.assignment.boolValue(it) })
    }

    @Test
    fun `discrete only float row certifies wide integer past double precision`() {
        val bound = 9007199254740992.0 // 2^53
        val above = 9007199254740993L // 2^53 + 1
        val row = Linear.real(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(1.0),
            realVars = intArrayOf(),
            realCoeffs = doubleArrayOf(),
            op = LinearOp.LE,
            bound = bound,
        )
        val forced = Problem(0, 1, arrayOf(IntDomain(above, above)), arrayOf(row))
        val initial = Sample(booleanArrayOf(), longArrayOf(above))
        val result = LocalSearchSolver(forced.bake()).solve(
            LocalSearchParams(initialAssignment = initial, maxFlips = 50, randomSeed = 1),
        )
        assertIs<SolveResult.Unknown>(result)
    }
}
