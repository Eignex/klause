package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.assertRealSetGrades
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class RealPowerInvariantTest {
    @Test
    fun `power move deltas should retain exponent and aliased result roles`() {
        for (exponent in listOf(0, 1, 2, 3)) {
            for (result in listOf(0, 1)) {
                val factor = Power(
                    Power.Coordinate.Real(SourceRealId(0)),
                    exponent,
                    Power.Coordinate.Real(SourceRealId(result)),
                )
                val source = realProblem(
                    factor,
                    realLower = doubleArrayOf(-10.0, -10.0),
                    realUpper = doubleArrayOf(10.0, 10.0),
                )
                val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
                for ((old, target) in listOf(-2.0 to 2.0, 0.0 to 1.0, 1.0 to 0.0)) {
                    state.assignment.setReal(0, old)
                    state.assignment.setReal(1, 4.0)
                    state.recompute()
                    state.assertRealSetGrades(target)
                }
            }
        }
    }

    @Test
    fun `power inverse repairs should retain negative odd roots and both even roots`() {
        for ((exponent, output, roots) in listOf(
            Triple(2, 4.0, setOf(-2.0, 2.0)),
            Triple(3, -8.0, setOf(-2.0)),
        )) {
            val factor = Power(
                Power.Coordinate.Real(SourceRealId(0)),
                exponent,
                Power.Coordinate.Real(SourceRealId(1)),
            )
            val source = realProblem(
                factor,
                realLower = doubleArrayOf(-3.0, output),
                realUpper = doubleArrayOf(3.0, output),
            )
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            state.assignment.setReal(0, 1.0)
            state.assignment.setReal(1, output)
            state.recompute()
            val sink = MoveSink()

            state.factors[0].proposeRepairMoves(state, 0, sink)

            assertEquals(roots.map { Move.RealSet(0, it) }.toSet(), sink.list.toSet())
            assertTrue(sink.list.all { state.netDelta(it) < 0 })
        }
    }

    @Test
    fun `non finite real power should remain violated when soft cap is zero`() {
        for ((exponent, input) in listOf(2 to 1e200, 0 to Double.POSITIVE_INFINITY)) {
            val factor = Power(
                Power.Coordinate.Real(SourceRealId(0)),
                exponent,
                Power.Coordinate.Real(SourceRealId(1)),
            )
            val source = realProblem(
                factor,
                realLower = doubleArrayOf(0.0, 0.0),
                realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            )
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            state.violationSoftCap = 0
            state.assignment.setReal(0, input)
            state.assignment.setReal(1, 0.0)

            state.recompute()

            assertTrue(state.factors[0].isViolated(state, 0))
            assertTrue(state.cost > 0L)
        }
    }
}
