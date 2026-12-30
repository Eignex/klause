package com.eignex.klause.backtrack

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PortfolioBoundExchangeTest {
    @Test
    fun `shared floor rounds outward and preserves optima across integer boundaries`() {
        val cases = listOf(
            // Positive above 2^53 where Long.toDouble rounds up to 9007199254740996.0.
            Triple(9_007_199_254_740_995L, 9_007_199_254_741_015L, 9_007_199_254_740_994.0),
            // Negative below -2^53 where Long.toDouble rounds up toward zero to -9007199254740992.0.
            Triple(-9_007_199_254_740_993L, -9_007_199_254_740_980L, -9_007_199_254_740_994.0),
            // Near Long.MAX_VALUE where Long.toDouble rounds up to 2^63.
            Triple(Long.MAX_VALUE - 5L, Long.MAX_VALUE, 9_223_372_036_854_774_784.0),
            // Exact 2^53 boundary converts without rounding.
            Triple(9_007_199_254_740_992L, 9_007_199_254_741_010L, 9_007_199_254_740_992.0),
            // Exact -2^63 boundary converts without rounding.
            Triple(Long.MIN_VALUE, Long.MIN_VALUE + 5L, Long.MIN_VALUE.toDouble()),
        )
        for ((minVal, maxVal, expectedFloor) in cases) {
            val problem = Problem(0, 1, arrayOf(IntDomain(minVal, maxVal)), emptyArray()).bake()
            val objective = LinearObjective(intCoefficients = longArrayOf(1L))
            var sharedFloor = Double.NEGATIVE_INFINITY
            val params = BacktrackParams(
                randomSeed = 0L,
                lpConfig = LpConfig.OFF,
                objectiveLowerBoundSink = { bound -> if (bound > sharedFloor) sharedFloor = bound },
                objectiveLowerBoundSupplier = { sharedFloor },
            )

            val first = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem).minimize(objective, params))
            val second = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem).minimize(objective, params))

            assertTrue(sharedFloor.isFinite())
            assertEquals(expectedFloor, sharedFloor)
            assertEquals(minVal, first.assignment.intValue(0))
            assertEquals(minVal, second.assignment.intValue(0))
        }
    }
}
