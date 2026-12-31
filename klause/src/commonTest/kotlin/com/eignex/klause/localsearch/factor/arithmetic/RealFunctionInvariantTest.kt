package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.arithmetic.evaluateRealFunction
import com.eignex.klause.factor.assertRealSetGrades
import com.eignex.klause.localsearch.ComputedReal
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.RealReader
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Move
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.exp
import kotlin.math.ln
import kotlin.math.sin
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class RealFunctionInvariantTest {
    @Test
    fun `unary and binary function move deltas should match full recompute`() {
        val unaryCases = listOf(
            RealFunction.Kind.SQRT to 4.0,
            RealFunction.Kind.EXP to 1.0,
            RealFunction.Kind.LN to 2.0,
            RealFunction.Kind.LOG2 to 8.0,
            RealFunction.Kind.LOG10 to 10.0,
            RealFunction.Kind.SIN to 0.5,
            RealFunction.Kind.COS to 0.5,
            RealFunction.Kind.TAN to 0.5,
            RealFunction.Kind.ASIN to 0.5,
            RealFunction.Kind.ACOS to 0.5,
            RealFunction.Kind.ATAN to 1.0,
            RealFunction.Kind.SINH to 1.0,
            RealFunction.Kind.COSH to 1.0,
            RealFunction.Kind.TANH to 0.5,
            RealFunction.Kind.ASINH to 1.0,
            RealFunction.Kind.ACOSH to 2.0,
            RealFunction.Kind.ATANH to 0.5,
            RealFunction.Kind.LOGISTIC to 0.5,
        )
        for ((kind, target) in unaryCases) {
            val source = realProblem(
                RealFunction(kind, 0, 1),
                realLower = doubleArrayOf(-10.0, -10.0),
                realUpper = doubleArrayOf(10.0, 10.0),
            )
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            state.assignment.setReal(0, 0.25)
            state.assignment.setReal(1, 0.75)
            state.recompute()
            state.assertRealSetGrades(target)
        }

        val powSource = realProblem(
            RealFunction(RealFunction.Kind.POW, 0, 1, 2),
            realLower = doubleArrayOf(-5.0, -5.0, -20.0),
            realUpper = doubleArrayOf(5.0, 5.0, 20.0),
        )
        val powState = LocalSearchState(LocalSearchModel.open(powSource), Random(1))
        powState.assignment.setReal(0, 2.0)
        powState.assignment.setReal(1, 3.0)
        powState.assignment.setReal(2, 5.0)
        powState.recompute()
        powState.assertRealSetGrades(3.0)
    }

    @Test
    fun `aliased argument and result should grade consistently`() {
        val source = realProblem(
            RealFunction(RealFunction.Kind.COS, 0, 0),
            realLower = doubleArrayOf(-5.0),
            realUpper = doubleArrayOf(5.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignment.setReal(0, 0.2)
        state.recompute()
        state.assertRealSetGrades(0.7390851332151607)
    }

    @Test
    fun `out of domain inputs should stay violated with zero soft cap and keep slope`() {
        val cases = listOf(
            Triple(RealFunction.Kind.SQRT, -4.0, -1.0),
            Triple(RealFunction.Kind.LN, -3.0, -0.5),
            Triple(RealFunction.Kind.ASIN, 3.0, 1.5),
            Triple(RealFunction.Kind.ACOSH, -2.0, 0.5),
            Triple(RealFunction.Kind.ATANH, 3.0, 1.2),
        )
        for ((kind, far, near) in cases) {
            val source = realProblem(
                RealFunction(kind, 0, 1),
                realLower = doubleArrayOf(-10.0, -10.0),
                realUpper = doubleArrayOf(10.0, 10.0),
            )
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            state.violationSoftCap = 0
            state.assignment.setReal(0, far)
            state.assignment.setReal(1, 0.0)
            state.recompute()
            val farCost = state.cost
            assertTrue(farCost > 0L, "$kind far out-of-domain should be violated")

            state.violationSoftCap = 16
            state.assignment.setReal(0, far)
            state.recompute()
            val farGraded = state.cost
            state.assignment.setReal(0, near)
            state.recompute()
            val nearGraded = state.cost
            assertTrue(nearGraded <= farGraded, "$kind moving toward domain should not raise violation")
        }
    }

    @Test
    fun `repairs should propose forward and inverse targets that lower violation`() {
        val expSource = realProblem(
            RealFunction(RealFunction.Kind.EXP, 0, 1),
            realLower = doubleArrayOf(-5.0, 0.1),
            realUpper = doubleArrayOf(5.0, 100.0),
        )
        val expState = LocalSearchState(LocalSearchModel.open(expSource), Random(1))
        expState.assignment.setReal(0, 0.0)
        expState.assignment.setReal(1, exp(2.0))
        expState.recompute()
        val expSink = MoveSink()
        expState.factors[0].proposeRepairMoves(expState, 0, expSink)
        assertTrue(expSink.list.any { it is Move.RealSet && it.varId == 0 && abs(it.newValue - 2.0) < 1e-12 })
        assertTrue(expSink.list.all { expState.netDelta(it) < 0L })

        val sinSource = realProblem(
            RealFunction(RealFunction.Kind.SIN, 0, 1),
            realLower = doubleArrayOf(-10.0, -1.0),
            realUpper = doubleArrayOf(10.0, 1.0),
        )
        val sinState = LocalSearchState(LocalSearchModel.open(sinSource), Random(1))
        sinState.assignment.setReal(0, 2.0 * PI + 0.1)
        sinState.assignment.setReal(1, sin(0.5))
        sinState.recompute()
        val sinSink = MoveSink()
        sinState.factors[0].proposeRepairMoves(sinState, 0, sinSink)
        assertTrue(
            sinSink.list.any { it is Move.RealSet && it.varId == 0 && abs(it.newValue - (2.0 * PI + 0.5)) < 1e-12 },
        )
        assertTrue(sinSink.list.all { sinState.netDelta(it) < 0L })

        val logiSource = realProblem(
            RealFunction(RealFunction.Kind.LOGISTIC, 0, 1),
            realLower = doubleArrayOf(-10.0, 0.01),
            realUpper = doubleArrayOf(10.0, 0.99),
        )
        val logiState = LocalSearchState(LocalSearchModel.open(logiSource), Random(1))
        logiState.assignment.setReal(0, 0.0)
        logiState.assignment.setReal(1, 0.75)
        logiState.recompute()
        val logiSink = MoveSink()
        logiState.factors[0].proposeRepairMoves(logiState, 0, logiSink)
        assertTrue(logiSink.list.any { it is Move.RealSet && it.varId == 0 && abs(it.newValue - ln(3.0)) < 1e-12 })
        assertTrue(logiSink.list.all { logiState.netDelta(it) < 0L })
    }

    @Test
    fun `computed real derivatives should match finite differences across elementary ops`() {
        val h = 1e-6
        val samples = listOf(
            RealFunction.Kind.SQRT to 2.25,
            RealFunction.Kind.EXP to 0.7,
            RealFunction.Kind.LN to 2.5,
            RealFunction.Kind.LOG2 to 3.0,
            RealFunction.Kind.LOG10 to 4.0,
            RealFunction.Kind.SIN to 0.8,
            RealFunction.Kind.COS to 0.8,
            RealFunction.Kind.TAN to 0.4,
            RealFunction.Kind.ASIN to 0.3,
            RealFunction.Kind.ACOS to 0.3,
            RealFunction.Kind.ATAN to 1.2,
            RealFunction.Kind.SINH to 0.6,
            RealFunction.Kind.COSH to 0.6,
            RealFunction.Kind.TANH to 0.5,
            RealFunction.Kind.ASINH to 0.9,
            RealFunction.Kind.ACOSH to 2.2,
            RealFunction.Kind.ATANH to 0.4,
            RealFunction.Kind.LOGISTIC to -0.7,
        )
        for ((kind, x) in samples) {
            val factor = RealFunction(kind, 0, 1)
            val source =
                realProblem(factor, realLower = doubleArrayOf(-10.0, -10.0), realUpper = doubleArrayOf(10.0, 10.0))
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            state.assignment.setReal(0, x)
            val computed = assertNotNull(ComputedReal.of(factor))
            val reader = RealReader { state.assignment.realValue(it) }
            assertEquals(evaluateRealFunction(kind, x), computed.value(state, reader), 1e-12)
            val numeric = (evaluateRealFunction(kind, x + h) - evaluateRealFunction(kind, x - h)) / (2.0 * h)
            assertTrue(abs(computed.slope(state, 0) - numeric) < 1e-6, "$kind slope mismatch")
        }

        val powFactor = RealFunction(RealFunction.Kind.POW, 0, 1, 2)
        val powSource = realProblem(
            powFactor,
            realLower = doubleArrayOf(0.1, -5.0, -20.0),
            realUpper = doubleArrayOf(10.0, 5.0, 20.0),
        )
        val powState = LocalSearchState(LocalSearchModel.open(powSource), Random(1))
        powState.assignment.setReal(0, 2.5)
        powState.assignment.setReal(1, 1.7)
        val powComputed = assertNotNull(ComputedReal.of(powFactor))
        val dA = (evaluateRealFunction(RealFunction.Kind.POW, 2.5 + h, 1.7) -
            evaluateRealFunction(RealFunction.Kind.POW, 2.5 - h, 1.7)) / (2.0 * h)
        val dB = (evaluateRealFunction(RealFunction.Kind.POW, 2.5, 1.7 + h) -
            evaluateRealFunction(RealFunction.Kind.POW, 2.5, 1.7 - h)) / (2.0 * h)
        assertTrue(abs(powComputed.slope(powState, 0) - dA) < 1e-6)
        assertTrue(abs(powComputed.slope(powState, 1) - dB) < 1e-6)
    }
}
