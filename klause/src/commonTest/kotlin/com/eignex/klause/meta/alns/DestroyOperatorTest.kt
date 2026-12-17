package com.eignex.klause.meta.alns

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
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
        val count = 16
        val problem = Problem(count, 0, emptyArray(), emptyList()).bake()
        val incumbent = Sample(BooleanArray(count), LongArray(0))
        val allowance = count + 5L
        var visits = 0L
        val cancellation = ExecutionControl(Cancellation { visits >= allowance }, WorkMeter { visits += it })

        val freed = DestroyOperator.Random.destroy(
            Random(17), problem, incumbent, LinearObjective(), 0.5, Assumptions.None, cancellation,
        )

        assertTrue(freed.isEmpty)
        assertEquals(allowance, visits)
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
            rng, problem, incumbent, LinearObjective(), 1.0, Assumptions.None, cancellation,
        )

        assertTrue(freed.isEmpty)
        assertEquals(Random(17).nextLong(), rng.nextLong())
    }

    @Test
    fun `reseeding should skip a variable already reached by a previous component`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
        )).bake()
        val incumbent = Sample(BooleanArray(4) { true }, LongArray(0))
        val draws = intArrayOf(0, 1, 1).iterator()
        val rng = object : Random() {
            override fun nextBits(bitCount: Int): Int = error("Expected a bounded draw")
            override fun nextInt(until: Int): Int = draws.nextInt()
        }

        val freed = DestroyOperator.AdjacencyRelated.destroy(rng, problem, incumbent, LinearObjective(), 0.75)

        assertContentEquals(intArrayOf(0, 1, 2), freed.bools)
    }

    @Test
    fun `cancellation during disconnected reseeding should discard the partial proposal`() {
        val count = 32
        val problem = Problem(count, 0, emptyArray(), emptyList()).bake()
        val incumbent = Sample(BooleanArray(count), LongArray(0))
        val allowance = count + 12L
        var visits = 0L
        val cancellation = ExecutionControl(Cancellation { visits >= allowance }, WorkMeter { visits += it })

        val freed = DestroyOperator.AdjacencyRelated.destroy(
            Random(17), problem, incumbent, LinearObjective(), 1.0, Assumptions.None, cancellation,
        )

        assertTrue(freed.isEmpty)
        assertEquals(allowance, visits)
    }

    @Test
    fun `overlapping wide factors should preserve the seeded connected neighborhood`() {
        val count = 1024
        val problem = Problem(
            count,
            0,
            emptyArray(),
            List(32) { Clause(IntArray(count) { Lit.make(it, true) }) },
        ).bake()
        val incumbent = Sample(BooleanArray(count) { true }, LongArray(0))
        val seed = Random(17).nextInt(count)

        for (fraction in listOf(0.25, 0.5, 1.0)) {
            val freed = DestroyOperator.AdjacencyRelated.destroy(
                Random(17),
                problem,
                incumbent,
                LinearObjective(),
                fraction,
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
            Random(17),
            problem,
            incumbent,
            LinearObjective(),
            1.0,
        )

        assertContentEquals(intArrayOf(0, 1, 2), freed.bools)
        assertContentEquals(intArrayOf(0, 1), freed.ints)
    }
}
