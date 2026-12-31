package com.eignex.klause.count

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.withPropagation
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BooleanCountComponentsTest {
    // One test drops `extra` by keeping only the first two factors.
    private fun disjointClauses(numBoolVars: Int = 4, vararg extra: Factor) = boolProblem(
        numBoolVars,
        Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
        Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        *extra,
    )

    private fun monolithic(problem: BakedProblem, config: ExactCountConfig): Sequence<Count> =
        AnytimeCounter.traverse(problem, config, CountCheckBudget(config.maxChecks)).map { it.snapshot(problem) }

    @Test
    fun `component products should match monolithic counts for every Boolean projection`() {
        val problem = disjointClauses(4, Clause(intArrayOf(Lit.make(2, false), Lit.make(3, false)))).bake()

        for (mask in 0 until 16) {
            val projection = (0 until 4).filter { mask and (1 shl it) != 0 }.toIntArray()
            val config = ExactCountConfig(samplingSet = projection)
            val ordinary = monolithic(problem, config).last()
            val product = AnytimeCounter.run(problem, config).last()

            assertTrue(ordinary.exact)
            assertEquals(ordinary, product, "projection=${projection.toList()}")
        }
    }

    @Test
    fun `an infeasible unprojected component should annihilate the count`() {
        val problem = disjointClauses(
            4,
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, false))),
        ).bake()
        val config = ExactCountConfig(samplingSet = intArrayOf(0))

        val result = AnytimeCounter.run(problem, config).last()

        assertEquals(monolithic(problem, config).last(), result)
        assertTrue(result.exact)
        assertEquals(0L, result.lower)
    }

    @Test
    fun `free projected columns should multiply component counts`() {
        val problem = disjointClauses(6).bake()

        val result = AnytimeCounter.run(problem, ExactCountConfig(samplingSet = intArrayOf(0, 2, 4))).last()

        assertTrue(result.exact)
        assertEquals(8L, result.lower)
    }

    @Test
    fun `conditioning should discharge a bridge regardless of literal order`() {
        for (position in 0..2) {
            val bridge = mutableListOf(Lit.make(0, true), Lit.make(2, true))
            bridge.add(position, Lit.make(4, true))
            val problem = disjointClauses(5, Clause(bridge.toIntArray())).bake()
                .countingScope(Assumptions(bools = mapOf(4 to true)))
            val config = ExactCountConfig()

            val result = AnytimeCounter.run(problem, config).last()

            assertNotNull(BooleanCountComponents.partition(problem, config))
            assertEquals(monolithic(problem, config).last(), result)
            assertTrue(result.exact)
            assertEquals(9L, result.lower)
        }
    }

    @Test
    fun `a live bridge should retain monolithic counting`() {
        val problem = disjointClauses(4, Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true)))).bake()
        val config = ExactCountConfig(maxChecks = 3L)

        assertNull(BooleanCountComponents.partition(problem, config))
        assertEquals(monolithic(problem, config).toList(), AnytimeCounter.run(problem, config).toList())
    }

    @Test
    fun `components should share one feasibility check allowance`() {
        val problem = disjointClauses().bake()
        val config = ExactCountConfig(samplingSet = intArrayOf(0, 2), maxChecks = 5L)

        val partial = AnytimeCounter.run(problem, config).last()
        val complete = AnytimeCounter.run(problem, config.copy(maxChecks = 6L)).last()

        assertEquals(2L, partial.lower)
        assertEquals(4L, partial.upper)
        assertFalse(partial.exact)
        assertTrue(complete.exact)
        assertEquals(4L, complete.lower)
    }

    @Test
    fun `stopping before an existential component should retain uncertainty`() {
        val problem = disjointClauses().bake()
        val config = ExactCountConfig(samplingSet = intArrayOf(0), maxChecks = 3L)

        val result = AnytimeCounter.run(problem, config).last()

        assertEquals(0L, result.lower)
        assertEquals(2L, result.upper)
        assertFalse(result.exact)
    }

    @Test
    fun `component intervals should tighten monotonically across budget boundaries`() {
        val problem = disjointClauses().bake()
        var previous = Count(0L, 0L, 16L, exact = false, confidence = 1.0)

        for (budget in 1L..14L) {
            val reports = AnytimeCounter.run(problem, ExactCountConfig(maxChecks = budget, reportEvery = 1L)).toList()

            for (report in reports) {
                assertTrue(report.lower <= 9L && report.upper >= 9L, "budget=$budget: $report")
                assertTrue(report.estimate in report.lower..report.upper)
            }
            for ((before, after) in reports.zipWithNext()) {
                assertTrue(after.lower >= before.lower)
                assertTrue(after.upper <= before.upper)
            }
            assertTrue(reports.last().lower >= previous.lower)
            assertTrue(reports.last().upper <= previous.upper)
            previous = reports.last()
        }
        assertTrue(previous.exact)
    }

    @Test
    fun `zero times an unresolved interval should be exactly zero`() {
        val problem = Problem(0, 0, emptyArray(), emptyArray()).bake()
        val zero = ExactCountInterval(BIG_ZERO, BIG_ZERO)
        val unknown = ExactCountInterval(BIG_ZERO, BIG_ONE)

        val result = (unknown * zero).snapshot(problem)

        assertEquals(0L, result.upper)
        assertTrue(result.exact)
    }

    @Test
    fun `free column mass beyond Long range should remain in the composed result`() {
        val problem = disjointClauses(67).bake()

        val result = AnytimeCounter.run(problem, ExactCountConfig(maxChecks = 14L)).last()

        assertEquals(Long.MAX_VALUE, result.lower)
        assertEquals(Long.MAX_VALUE, result.upper)
        assertFalse(result.exact)
    }

    @Test
    fun `empty projections should use one whole model feasibility check`() {
        val problem = disjointClauses().bake()

        for (config in listOf(
            ExactCountConfig(samplingSet = intArrayOf(), maxChecks = 1L),
            ExactCountConfig(intSamplingSet = intArrayOf(), maxChecks = 1L),
        )) {
            val result = AnytimeCounter.run(problem, config).last()

            assertTrue(result.exact)
            assertEquals(1L, result.lower)
        }
    }

    @Test
    fun `unsupported globals and custom projections should retain the monolithic fallback`() {
        val problem = disjointClauses(4, Cardinality(IntArray(4) { Lit.make(it, true) }, min = 1, max = 2))
        val config = ExactCountConfig(maxChecks = 3L)

        val clausesOnly = problem.withFactors(problem.factors.copyOfRange(0, 2))
        val custom = FactorProjectionProviders.Empty.withPropagation(
            PropagationProjectionProvider { BuiltInPropagationProjectionProvider.select(it) },
        )
        for (baked in listOf(problem.bake(), clausesOnly.bake(custom))) {
            assertNull(BooleanCountComponents.partition(baked, config))
            assertEquals(monolithic(baked, config).toList(), AnytimeCounter.run(baked, config).toList())
        }
    }

    @Test
    fun `real ownership should decline Boolean component counting`() {
        val problem = Problem(4, 0, emptyArray(), listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        ), numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()

        assertNull(BooleanCountComponents.partition(problem, ExactCountConfig()))
    }

    @Test
    fun `integer holes should retain monolithic projected counting`() {
        val domain = IntDomain(-2, 2).excludeValues(longArrayOf(-1, 1))!!
        val problem = Problem(4, 1, arrayOf(domain), listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        )).bake()
        val config = ExactCountConfig(intSamplingSet = intArrayOf(0))

        val result = AnytimeCounter.run(problem, config).last()

        assertNull(BooleanCountComponents.partition(problem, config))
        assertEquals(monolithic(problem, config).last(), result)
        assertTrue(result.exact)
        assertEquals(3L, result.lower)
    }

    @Test
    fun `caller cancellation should stop component counting with sound bounds`() {
        val problem = disjointClauses().bake()
        var polls = 0

        val result = AnytimeCounter.run(
            problem,
            ExactCountConfig(cancellation = ExecutionControl { ++polls > 4 }),
        ).last()

        assertFalse(result.exact)
        assertEquals(1.0, result.confidence)
        assertTrue(result.lower <= 9L && result.upper >= 9L)
        assertTrue(result.lower < result.upper)
    }
}
