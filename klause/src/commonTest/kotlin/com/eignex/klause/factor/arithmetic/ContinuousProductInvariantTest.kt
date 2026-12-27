package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.assertRealSetGrades
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ContinuousProductInvariantTest {
    // Real 1 is the square of real 0, which takes the first value when Boolean 0 holds and the second when it does not.
    private fun guardedSquareState(vararg values: Double): LocalSearchState {
        val source = realProblem(
            Product.real(0, 0, 1, 0, values, intArrayOf(Lit.make(0, true), Lit.make(0, false))),
            numBoolVars = 1,
            realLower = DoubleArray(2),
            realUpper = DoubleArray(2) { 1.0 },
        )
        return LocalSearchState(LocalSearchModel.open(source), Random(1))
    }

    @Test
    fun `product move deltas should replace every aliased real role`() {
        for ((a, b, result) in listOf(
            Triple(0, 1, 2),
            Triple(0, 0, 1),
            Triple(0, 1, 0),
            Triple(1, 0, 0),
            Triple(0, 0, 0),
        )) {
            val source = realProblem(
                Product.real(a, b, result),
                realLower = DoubleArray(3) { -10.0 },
                realUpper = DoubleArray(3) { 10.0 },
            )
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            for ((old, target) in listOf(-3.0 to 2.0, 0.0 to 1.0, 1.0 to 0.0)) {
                state.assignment.setReal(0, old)
                state.assignment.setReal(1, 4.0)
                state.assignment.setReal(2, 6.0)
                state.recompute()
                state.assertRealSetGrades(target)
            }
        }
    }

    @Test
    fun `finite choice guard flips should agree with complete numerical regrading`() {
        val state = guardedSquareState(0.125, 0.375)
        for (value in listOf(0.125, 0.375)) {
            state.assignment.setReal(0, value)
            state.assignment.setReal(1, value * value)
            state.assignment.setBool(0, true)
            state.recompute()
            val before = state.cost
            val predicted = state.netDelta(Move.BoolFlip(0))
            state.assignment.setBool(0, false)
            val applied = state.factors[0].applyBoolFlip(state, 0, 0)
            state.recompute()

            assertEquals(state.cost - before, predicted)
            assertEquals(predicted, applied.toLong())
        }
    }

    @Test
    fun `nearby declared values should keep distinct source guard truth`() {
        val values = doubleArrayOf(0.125, 0.125 + 1e-12)
        val state = guardedSquareState(*values)
        for (index in values.indices) {
            state.assignment.setReal(0, values[index])
            state.assignment.setReal(1, values[index] * values[index])
            state.assignment.setBool(0, index == 0)

            state.recompute()

            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `square inverse repairs should retain both signs within declared bounds`() {
        val source = realProblem(
            Product.real(0, 0, 1),
            realLower = doubleArrayOf(-3.0, 4.0),
            realUpper = doubleArrayOf(3.0, 4.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignment.setReal(0, 1.0)
        state.assignment.setReal(1, 4.0)
        state.recompute()
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        assertEquals(setOf(Move.RealSet(0, -2.0), Move.RealSet(0, 2.0)), sink.list.toSet())
        assertTrue(sink.list.all { state.netDelta(it) < 0 })
    }

    @Test
    fun `overflowing product should never receive zero numerical violation`() {
        val source = realProblem(
            Product.real(0, 0, 1),
            realLower = doubleArrayOf(1.0, 1.0),
            realUpper = doubleArrayOf(Double.MAX_VALUE, 1.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignment.setReal(0, Double.MAX_VALUE)
        state.assignment.setReal(1, 1.0)

        state.recompute()

        assertTrue(state.cost > 0)
    }

    @Test
    fun `overflowing real product should remain violated when soft cap is zero`() {
        val source = realProblem(
            Product.real(0, 1, 2),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(Double.MAX_VALUE, Double.MAX_VALUE, Double.MAX_VALUE),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.violationSoftCap = 0
        state.assignment.setReal(0, 1e200)
        state.assignment.setReal(1, 1e200)
        state.assignment.setReal(2, 0.0)

        state.recompute()

        assertTrue(state.factors[0].isViolated(state, 0))
        assertTrue(state.factors[0].violationDegree(state, 0) > 0)
        assertTrue(state.cost > 0L)
    }
}
