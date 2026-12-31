package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ApproxMCTest {

    @Test
    fun `hash scaled cell counts should saturate beyond the public count range`() {
        val cases = listOf(
            Triple(3, 60, 3L shl 60),
            Triple(2, 62, Long.MAX_VALUE),
            Triple(1, 63, Long.MAX_VALUE),
            Triple(1, 64, Long.MAX_VALUE),
            Triple(0, 64, 0L),
        )

        for ((count, hashes, expected) in cases) {
            assertEquals(expected, ApproxMC.scaleCellCount(count, hashes), "count=$count hashes=$hashes")
        }
    }

    @Test
    fun `small problem should be counted exactly without hashing`() {
        val p = boolProblem(3)
        val r = BacktrackSolver(p.bake()).approximateCount(ApproxCountConfig(seed = 0L))
        assertTrue(r.exact)
        assertEquals(8L, r.estimate)
    }

    @Test
    fun `projected count should count a subset of variables`() {
        // 16 reachable projections stay below the cell threshold, so the count is exact.
        val p = boolProblem(6)
        val r = BacktrackSolver(p.bake()).approximateCount(
            ApproxCountConfig(epsilon = 0.8, delta = 0.35, samplingSet = intArrayOf(0, 1, 2, 3), seed = 5L),
        )
        assertWithinBand(16L, r.estimate, 0.8)
    }

    @Test
    fun `unsat instance should count zero`() {
        val p = boolProblem(1, Clause(intArrayOf(Lit.make(0, true))), Clause(intArrayOf(Lit.make(0, false))))
        val r = BacktrackSolver(p.bake()).approximateCount(ApproxCountConfig(seed = 0L))
        assertEquals(0L, r.estimate)
        assertTrue(r.exact)
    }

    @Test
    fun `unconstrained reals should be existential in projected counting`() {
        for (max in listOf(1L, 2L)) {
            val model = realProblem(
                numBoolVars = 1,
                intDomains = arrayOf(IntDomain(1, max)),
                realLower = doubleArrayOf(2.0, Double.NEGATIVE_INFINITY),
                realUpper = doubleArrayOf(3.0, Double.POSITIVE_INFINITY),
            )

            val count = BacktrackSolver.withLp(model.bake()).approximateCount(ApproxCountConfig(seed = 0L))

            assertTrue(count.exact)
            assertEquals(2 * max, count.estimate)
        }
    }

    @Test
    fun `real constraints should exclude infeasible integer projections in counting`() {
        for (max in listOf(1L, 2L)) {
            val model = tripledRealProblem(IntDomain(1, max))

            val count = BacktrackSolver.withLp(model.bake()).approximateCount(
                ApproxCountConfig(samplingSet = intArrayOf(), intSamplingSet = intArrayOf(0), seed = 0L),
            )

            assertTrue(count.exact)
            assertEquals(1L, count.estimate)
        }
    }

    @Test
    fun `empty real interval should have zero projected models`() {
        for (max in listOf(1L, 2L)) {
            val model = realProblem(
                intDomains = arrayOf(IntDomain(1, max)),
                realLower = doubleArrayOf(2.0),
                realUpper = doubleArrayOf(1.0),
            )

            val count = BacktrackSolver.withLp(model.bake()).approximateCount(ApproxCountConfig(seed = 0L))

            assertTrue(count.exact)
            assertEquals(0L, count.estimate)
        }
    }

    @Test
    fun `conditioned mixed counts should restore Boolean pins and integer holes`() {
        val model = realProblem(
            numBoolVars = 1,
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(2.0),
            realUpper = doubleArrayOf(3.0),
        ).bake()
        val config = ApproxCountConfig(seed = 0L)
        BacktrackSolver.withLp(model).session().use { session ->
            session.push(Assumptions(bools = mapOf(0 to true)).withIntHole(0, 1L))
            assertEquals(2L, session.approximateCount(config).estimate)
            session.push(Assumptions(ints = mapOf(0 to 2L)))
            assertEquals(1L, session.approximateCount(config).estimate)
            session.pop()
            assertEquals(2L, session.approximateCount(config).estimate)
            session.pop()
            assertEquals(6L, session.approximateCount(config).estimate)
        }
        assertEquals(3L, model.rootIntDomain(0).valueCount)
    }

    @Test
    fun `caller cancellation should stop approximate counting undecided`() {
        val model = boolProblem(7).bake()
        var polls = 0

        val count = BacktrackSolver(model).approximateCount(
            ApproxCountConfig(seed = 0L, cancellation = ExecutionControl { ++polls > 25 }),
        )

        assertFalse(count.exact)
        assertEquals(0.0, count.confidence)
        assertEquals(Long.MAX_VALUE, count.upper)
        assertTrue(count.lower in 0L..128L)
    }

    @Test
    fun `approximate counting should probe the final hash prefix when galloping overshoots`() {
        val model = boolProblem(15).bake()

        val count = BacktrackSolver(model).approximateCount(
            ApproxCountConfig(epsilon = 2.0, delta = 0.9, seed = 0L),
        )

        assertFalse(count.exact)
        assertEquals(0.1, count.confidence, 1e-12)
        assertWithinBand(1L shl 15, count.estimate, 2.0)
    }

    @Test
    fun `subnormal failure probability should not overflow iteration count`() {
        assertEquals(17_535, ApproxMC.iterationCount(1e-310))
        val minCount = ApproxMC.iterationCount(Double.MIN_VALUE)
        assertTrue(minCount in 18_000..19_000 && minCount % 2 == 1)

        var polls = 0
        val count = BacktrackSolver(boolProblem(7).bake()).approximateCount(
            ApproxCountConfig(delta = 1e-310, seed = 0L, cancellation = ExecutionControl { ++polls > 40 }),
        )

        assertFalse(count.exact)
        assertEquals(0.0, count.confidence)
    }

    @Test
    fun `approximate counting should draw hash rows lazily on wide projections`() {
        var polls = 0
        val count = BacktrackSolver(boolProblem(100_000).bake()).approximateCount(
            ApproxCountConfig(seed = 0L, cancellation = ExecutionControl { ++polls > 300 }),
        )

        assertFalse(count.exact)
        assertEquals(0.0, count.confidence)
    }

    @Test
    fun `approximate counting should handle sparse integers wider than 31 bits`() {
        val widePair = intDomainFromSurvivors(longArrayOf(0L, 4_294_967_296L))
        val single = BacktrackSolver(intColumns(widePair).bake()).approximateCount(ApproxCountConfig(seed = 0L))
        assertTrue(single.exact)
        assertEquals(2L, single.estimate)

        val mixed = Problem(3, 2, Array(2) { widePair }, emptyArray()).bake()
        val hashed = BacktrackSolver(mixed).approximateCount(
            ApproxCountConfig(epsilon = 4.0, delta = 0.9, seed = 0L),
        )
        assertFalse(hashed.exact)
        assertEquals(0.1, hashed.confidence, 1e-12)
        assertWithinBand(32L, hashed.estimate, 4.0)
    }

    private fun assertWithinBand(exact: Long, estimate: Long, eps: Double) {
        val lo = exact / (1.0 + eps)
        val hi = exact * (1.0 + eps)
        assertTrue(
            estimate >= lo && estimate <= hi,
            "estimate $estimate outside (1±$eps) band [$lo, $hi] of exact $exact",
        )
    }
}
