package com.eignex.klause.backtrack

import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.pipeline.finite.complete
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.util.TWO_POW_63
import com.eignex.klause.util.powerOfTwo
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class PortfolioBoundExchangeTest {
    private data class PublishCase(
        val coeff: Long,
        val constant: Long,
        val minVal: Long,
        val maxVal: Long,
        val expectedFloor: Double,
        val expectedOptVar: Long,
    )

    private data class ApplyCase(
        val coeff: Long,
        val constant: Long,
        val minVal: Long,
        val maxVal: Long,
        val suppliedFloor: Double,
        val expectedOptVar: Long,
    )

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
                relaxation = LpBacktrackConfig(lpConfig = LpConfig.OFF),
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

    @Test
    fun `published floor converts single integer objective coefficient and constant with outward rounding`() {
        val cases = listOf(
            PublishCase(2L, 0L, -3L, -2L, expectedFloor = -6.0, expectedOptVar = -3L),
            PublishCase(2L, 0L, 2L, 5L, expectedFloor = 4.0, expectedOptVar = 2L),
            PublishCase(-2L, 0L, 2L, 5L, expectedFloor = -10.0, expectedOptVar = 5L),
            PublishCase(1L, -10L, 2L, 5L, expectedFloor = -8.0, expectedOptVar = 2L),
            PublishCase(3L, -10L, -2L, 4L, expectedFloor = -16.0, expectedOptVar = -2L),
            PublishCase(-3L, 7L, -2L, 4L, expectedFloor = -5.0, expectedOptVar = 4L),
            PublishCase(
                coeff = 2L,
                constant = 0L,
                minVal = 9_007_199_254_740_995L,
                maxVal = 9_007_199_254_741_015L,
                expectedFloor = 18_014_398_509_481_988.0,
                expectedOptVar = 9_007_199_254_740_995L,
            ),
            PublishCase(
                coeff = -1L,
                constant = 0L,
                minVal = 9_007_199_254_740_980L,
                maxVal = 9_007_199_254_740_993L,
                expectedFloor = -9_007_199_254_740_994.0,
                expectedOptVar = 9_007_199_254_740_993L,
            ),
            PublishCase(
                coeff = 2L,
                constant = 0L,
                minVal = Long.MAX_VALUE - 5L,
                maxVal = Long.MAX_VALUE,
                expectedFloor = powerOfTwo(64).nextDown(),
                expectedOptVar = Long.MAX_VALUE - 5L,
            ),
            PublishCase(
                coeff = -1L,
                constant = 0L,
                minVal = Long.MIN_VALUE,
                maxVal = Long.MIN_VALUE,
                expectedFloor = TWO_POW_63,
                expectedOptVar = Long.MIN_VALUE,
            ),
            PublishCase(
                coeff = 1L,
                constant = Long.MAX_VALUE,
                minVal = 1L,
                maxVal = 5L,
                expectedFloor = TWO_POW_63,
                expectedOptVar = 1L,
            ),
            PublishCase(
                coeff = Long.MIN_VALUE,
                constant = Long.MIN_VALUE,
                minVal = Long.MAX_VALUE - 5L,
                maxVal = Long.MAX_VALUE,
                expectedFloor = -powerOfTwo(126),
                expectedOptVar = Long.MAX_VALUE,
            ),
            PublishCase(
                coeff = Long.MIN_VALUE,
                constant = Long.MIN_VALUE,
                minVal = Long.MIN_VALUE,
                maxVal = Long.MIN_VALUE + 5L,
                expectedFloor = powerOfTwo(126).nextDown(),
                expectedOptVar = Long.MIN_VALUE + 5L,
            ),
        )
        for (case in cases) {
            val problem = Problem(0, 1, arrayOf(IntDomain(case.minVal, case.maxVal)), emptyArray()).bake()
            val objective = LinearObjective(intCoefficients = longArrayOf(case.coeff), constant = case.constant)
            var sharedFloor = Double.NEGATIVE_INFINITY
            val params = BacktrackParams(
                randomSeed = 0L,
                relaxation = LpBacktrackConfig(lpConfig = LpConfig.OFF),
                objectiveLowerBoundSink = { bound -> if (bound > sharedFloor) sharedFloor = bound },
                objectiveLowerBoundSupplier = { sharedFloor },
            )

            val first = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem).minimize(objective, params))
            val second = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem).minimize(objective, params))

            assertTrue(sharedFloor.isFinite(), "expected finite floor for $case")
            assertEquals(case.expectedFloor, sharedFloor, "floor mismatch for $case")
            assertEquals(case.expectedOptVar, first.assignment.intValue(0), "first optimum mismatch for $case")
            assertEquals(case.expectedOptVar, second.assignment.intValue(0), "second optimum mismatch for $case")
        }
    }

    @Test
    fun `shared floor tightens single integer objective variable using coefficient and constant`() {
        val cases = listOf(
            ApplyCase(2L, 0L, 2L, 5L, suppliedFloor = 4.0, expectedOptVar = 2L),
            ApplyCase(2L, 0L, 2L, 5L, suppliedFloor = 5.0, expectedOptVar = 3L),
            ApplyCase(2L, 0L, -3L, -2L, suppliedFloor = -5.0, expectedOptVar = -2L),
            ApplyCase(-2L, 0L, 2L, 5L, suppliedFloor = -10.0, expectedOptVar = 5L),
            ApplyCase(-2L, 0L, 2L, 5L, suppliedFloor = -7.0, expectedOptVar = 3L),
            ApplyCase(-2L, 0L, -5L, -2L, suppliedFloor = 7.0, expectedOptVar = -4L),
            ApplyCase(1L, -10L, 2L, 5L, suppliedFloor = -8.0, expectedOptVar = 2L),
            ApplyCase(1L, -10L, 2L, 5L, suppliedFloor = -6.5, expectedOptVar = 4L),
            ApplyCase(2L, -10L, 2L, 5L, suppliedFloor = -5.0, expectedOptVar = 3L),
            ApplyCase(-2L, 10L, 2L, 5L, suppliedFloor = 3.0, expectedOptVar = 3L),
            ApplyCase(
                coeff = 1L,
                constant = Long.MAX_VALUE,
                minVal = 1L,
                maxVal = 3000L,
                suppliedFloor = TWO_POW_63.nextUp(),
                expectedOptVar = 2049L,
            ),
            ApplyCase(2L, 0L, 2L, 5L, suppliedFloor = -1e30, expectedOptVar = 2L),
            ApplyCase(-2L, 0L, 2L, 5L, suppliedFloor = -1e30, expectedOptVar = 5L),
        )
        for (case in cases) {
            val problem = Problem(0, 1, arrayOf(IntDomain(case.minVal, case.maxVal)), emptyArray()).bake()
            val objective = LinearObjective(intCoefficients = longArrayOf(case.coeff), constant = case.constant)
            val params = BacktrackParams(
                randomSeed = 0L,
                relaxation = LpBacktrackConfig(lpConfig = LpConfig.OFF),
                objectiveLowerBoundSupplier = { case.suppliedFloor },
            )

            val result = assertIs<MinimizeResult.Optimal>(BacktrackSolver(problem).minimize(objective, params))

            assertEquals(case.expectedOptVar, result.assignment.intValue(0), "applied floor mismatch for $case")
        }
    }

    @Test
    fun `xcsp3 independent blocks with weighted objectives prove the true optimum`() {
        val xml = """
            <instance format="XCSP3" type="COP">
              <variables>
                <var id="x"> -4..-3 </var>
                <var id="t"> 0..1000 </var>
                <var id="y"> -4..-3 </var>
                <var id="u"> 0..1000 </var>
              </variables>
              <constraints>
                <intension> eq(t,mul(x,x)) </intension>
                <intension> eq(u,mul(y,y)) </intension>
              </constraints>
              <objectives>
                <minimize type="sum"> <list> x y </list> <coeffs> 3 5 </coeffs> </minimize>
              </objectives>
            </instance>
        """.trimIndent()
        val parsed = Xcsp3.parse(xml)
        val objective = assertNotNull(parsed.objective).toLinearObjective()
        val shape = FiniteSolveShape(parsed.problem, true, false, objective)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 4).finiteRequest(
            shape,
            FiniteEngine.MIXED,
            cores = 1,
            randomSeed = 0L,
        )

        val outcome = request.complete()

        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        val sample = assertNotNull(outcome.bestSample)
        assertEquals(-32L, objective.evaluateLong(sample))
        assertEquals(-4L, sample.intValue(parsed.intVarNames.getValue("x")))
        assertEquals(-4L, sample.intValue(parsed.intVarNames.getValue("y")))
    }
}
