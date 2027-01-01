package com.eignex.klause.lp.engine

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.math.abs
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class LpScalingCostTest(private val costScale: Double) {
    @Test
    fun `extreme objective costs scale by a shared power of two and recover source duals and optimum`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 2.0, cost = 1.0 * costScale)
        val y = builder.addRealVar(0.0, null, cost = 2.0 * costScale)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.GE, 3.0)
        val model = builder.build(Sense.MINIMIZE)

        val view = LpScalingView.create(model, LpScalingOptions(numericalMode = true))

        assertTrue(view.applied)
        assertTrue(if (costScale > 1.0) view.costExponent < 0 else view.costExponent > 0)
        assertTrue(abs(view.costD(x)) in 0.25..4.0)
        assertEquals(2.0.pow(-view.costExponent), view.sourceDual(0, 1.0), 0.0)
        assertEquals(1.0, view.sourceRayDual(0, 1.0), 0.0)

        val solved = assertNotNull(
            RevisedSimplex(
                model,
                scalingOptions = LpScalingOptions(numericalMode = true),
                numericalMode = true,
            ).use { it.solve() },
        )
        assertTrue(solved.optimal)
        assertEquals(2.0, solved.primal[x], 1e-6)
        assertEquals(1.0, solved.primal[y], 1e-6)
        assertEquals(4.0 * costScale, solved.objective, 4.0 * costScale * 1e-6)
        assertEquals(-2.0 * costScale, solved.duals[0], 2.0 * costScale * 1e-6)
    }

    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "costScale={0}")
        fun parameters(): List<Array<Any>> = listOf(
            arrayOf(1e15),
            arrayOf(1e-10),
        )
    }
}
