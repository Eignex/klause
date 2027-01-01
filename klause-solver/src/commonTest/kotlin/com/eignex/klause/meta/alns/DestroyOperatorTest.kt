package com.eignex.klause.meta.alns

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.RootLpPoint
import com.eignex.klause.solver.search.SharedRootLpPoint
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class DestroyOperatorTest {
    @Test
    fun `cancellation during the random shuffle should discard the proposal`() {
        assertStoppedDestroyDiscards(DestroyOperator.Random, count = 16, fraction = 0.5, allowance = 21L)
    }

    @Test
    fun `the graph build budget should stop before sampling a neighborhood`() {
        val count = 64
        val problem = Problem(count, 0, emptyArray(), arrayOf(Clause(IntArray(count) { Lit.make(it, true) }))).bake()
        val incumbent = Sample(BooleanArray(count) { true }, LongArray(0))
        val allowance = count + 10L
        var visits = 0L
        val cancellation = ExecutionControl(Cancellation { visits >= allowance }, WorkMeter { visits += it })
        val rng = Random(17)

        val freed = DestroyOperator.AdjacencyRelated.destroy(
            DestroyRequest(rng, problem, incumbent, LinearObjective(), 1.0, Assumptions.None, cancellation),
        )

        assertTrue(freed.isEmpty)
        assertEquals(Random(17).nextLong(), rng.nextLong())
    }

    @Test
    fun `reseeding should skip a variable already reached by a previous component`() {
        val problem = boolProblem(4, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))).bake()
        val incumbent = Sample(BooleanArray(4) { true }, LongArray(0))
        val draws = intArrayOf(0, 1, 1).iterator()
        val rng = object : Random() {
            override fun nextBits(bitCount: Int): Int = error("Expected a bounded draw")
            override fun nextInt(until: Int): Int = draws.nextInt()
        }

        val freed = DestroyOperator.AdjacencyRelated.destroy(
            DestroyRequest(rng, problem, incumbent, LinearObjective(), 0.75),
        )

        assertContentEquals(intArrayOf(0, 1, 2), freed.bools)
    }

    @Test
    fun `cancellation during disconnected reseeding should discard the partial proposal`() {
        assertStoppedDestroyDiscards(DestroyOperator.AdjacencyRelated, count = 32, fraction = 1.0, allowance = 44L)
    }

    @Test
    fun `overlapping wide factors should preserve the seeded connected neighborhood`() {
        val count = 1024
        val problem = boolProblem(count, *Array<Factor>(32) { Clause(IntArray(count) { Lit.make(it, true) }) }).bake()
        val incumbent = Sample(BooleanArray(count) { true }, LongArray(0))
        val seed = Random(17).nextInt(count)

        for (fraction in listOf(0.25, 0.5, 1.0)) {
            val freed = DestroyOperator.AdjacencyRelated.destroy(
                DestroyRequest(Random(17), problem, incumbent, LinearObjective(), fraction),
            )

            val expected = (listOf(seed) + (0 until count).filter { it != seed })
                .take((fraction * count).toInt()).sorted().toIntArray()
            assertContentEquals(expected, freed.bools)
            assertContentEquals(IntArray(0), freed.ints)
        }
    }

    @Test
    fun `disconnected neighborhoods should retain both finite coordinate spaces`() {
        val problem = Problem(3, 2, Array(2) { IntDomain(0, 1) }, emptyList()).bake()
        val incumbent = Sample(BooleanArray(3), LongArray(2))

        val freed = DestroyOperator.AdjacencyRelated.destroy(
            DestroyRequest(Random(17), problem, incumbent, LinearObjective(), 1.0),
        )

        assertContentEquals(intArrayOf(0, 1, 2), freed.bools)
        assertContentEquals(intArrayOf(0, 1), freed.ints)
    }

    @Test
    fun `worst objective should target signed improving slack under negative coefficients`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyList()).bake()
        // Minimizing -10*x0 - 10*x1: x0=10 is already at its optimal bound (slack 0); x1=0 has slack 100.
        val incumbent = Sample(BooleanArray(0), longArrayOf(10L, 0L))
        val objective = LinearObjective(intCoefficients = longArrayOf(-10L, -10L))

        val rng = object : Random() {
            override fun nextBits(bitCount: Int): Int = 0
            override fun nextDouble(): Double = 0.0
        }
        val freed = DestroyOperator.WorstObjective.destroy(DestroyRequest(rng, problem, incumbent, objective, 0.5))

        assertContentEquals(intArrayOf(1), freed.ints)
    }

    @Test
    fun `rins destroy should keep variables matching root LP fixed and free disagreeing variables`() {
        val problem = Problem(2, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), emptyList()).bake()
        val incumbent = Sample(booleanArrayOf(true, false), longArrayOf(5L, 2L))
        val shared = SharedRootLpPoint().apply {
            publish(
                RootLpPoint(
                    boolValues = doubleArrayOf(1.0, 0.8),
                    intValues = doubleArrayOf(5.0, 7.5),
                    realValues = doubleArrayOf(),
                    boolKnown = booleanArrayOf(true, true),
                    intKnown = booleanArrayOf(true, true),
                    realKnown = booleanArrayOf(),
                ),
            )
        }

        val freed = DestroyOperator.rins(shared).destroy(
            DestroyRequest(Random(7), problem, incumbent, LinearObjective(), 0.5),
        )

        assertContentEquals(intArrayOf(1), freed.bools)
        assertContentEquals(intArrayOf(1), freed.ints)
    }

    @Test
    fun `rins destroy should fall back to adjacency when no root LP point is available`() {
        val problem = Problem(3, 0, emptyArray(), emptyList()).bake()
        val incumbent = Sample(BooleanArray(3), LongArray(0))
        val shared = SharedRootLpPoint()

        val freed = DestroyOperator.rins(shared).destroy(
            DestroyRequest(Random(7), problem, incumbent, LinearObjective(), 1.0),
        )

        assertContentEquals(intArrayOf(0, 1, 2), freed.bools)
    }

    @Test
    fun `cached adjacency should reuse occurrences across iterations without rebuilding`() {
        val count = 32
        val problem = Problem(count, 0, emptyArray(), arrayOf(Clause(IntArray(count) { Lit.make(it, true) }))).bake()
        val incumbent = Sample(BooleanArray(count) { true }, LongArray(0))
        val cache = AdjacencyCache()
        var firstVisits = 0L
        val firstMeter = ExecutionControl(Cancellation { false }, WorkMeter { firstVisits += it })

        val first = DestroyOperator.AdjacencyRelated.destroy(
            DestroyRequest(Random(17), problem, incumbent, LinearObjective(), 0.25, cancellation = firstMeter,
                adjacencyCache = cache),
        )
        var secondVisits = 0L
        val tightBudget = ExecutionControl(
            Cancellation { secondVisits >= firstVisits - 1L },
            WorkMeter { secondVisits += it },
        )
        val second = DestroyOperator.AdjacencyRelated.destroy(
            DestroyRequest(Random(17), problem, incumbent, LinearObjective(), 0.25, cancellation = tightBudget,
                adjacencyCache = cache),
        )

        assertContentEquals(first.bools, second.bools)
        assertTrue(
            secondVisits < firstVisits / 2L,
            "expected cached reuse ($secondVisits) well below build ($firstVisits)",
        )
    }

    private fun assertStoppedDestroyDiscards(operator: DestroyOperator, count: Int, fraction: Double, allowance: Long) {
        val problem = Problem(count, 0, emptyArray(), emptyList()).bake()
        val incumbent = Sample(BooleanArray(count), LongArray(0))
        var visits = 0L
        val cancellation = ExecutionControl(Cancellation { visits >= allowance }, WorkMeter { visits += it })

        val freed = operator.destroy(
            DestroyRequest(Random(17), problem, incumbent, LinearObjective(), fraction, Assumptions.None, cancellation),
        )

        assertTrue(freed.isEmpty)
        assertEquals(allowance, visits)
    }
}
