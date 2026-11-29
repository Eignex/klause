package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RestartedPdhgTest {
    @Test
    fun `unscaled multipliers give a checked bound on a shifted model`() {
        val model = LpBuilder().apply {
            val x = addVar(100L, 109L, cost = 1L)
            addRow(intArrayOf(x), longArrayOf(8L), Relation.GE, 824L)
        }.build(Sense.MINIMIZE)
        val producer = assertNotNull(RestartedPdhg.open(model, ExecutionControl.Never, 1000L).producer)

        val bounds = List(12) {
            producer.advance(ExecutionControl.Never, 1000L, 8)
            val duals = assertNotNull(producer.multipliers(ExecutionControl.Never))
            certifyLpBoundOnly(model, duals, ReconstructionLimits()).bound?.value
        }.filterNotNull()

        assertTrue(bounds.all { it <= BigFraction.ofLong(103L) })
        assertTrue(bounds.any { it > BigFraction.ofLong(102L) })
    }

    @Test
    fun `missing minimizing side declines an unsupported iterate`() {
        val model = LpBuilder().apply {
            addRealVar(0.0, null, cost = -1.0)
        }.build(Sense.MINIMIZE)
        val producer = assertNotNull(RestartedPdhg.open(model, ExecutionControl.Never, 1000L).producer)

        val duals = assertNotNull(producer.multipliers(ExecutionControl.Never))
        val checked = certifyLpBoundOnly(model, duals, ReconstructionLimits())

        assertNull(checked.bound)
    }

    @Test
    fun `interrupted iteration preserves the multiplier and can resume`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 10L, cost = 1L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 5L)
        }.build(Sense.MINIMIZE)
        val producer = assertNotNull(RestartedPdhg.open(model, ExecutionControl.Never, 1000L).producer)
        val original = assertNotNull(producer.multipliers(ExecutionControl.Never))
        var polls = 0
        val stop = ExecutionControl { ++polls >= 4 }

        val interrupted = producer.advance(stop, 1000L, 1)
        val retained = producer.multipliers(ExecutionControl.Never)
        val resumed = producer.advance(ExecutionControl.Never, 1000L, 1)

        assertEquals(PdhgStop.CANCELLED, interrupted.stop)
        assertEquals(0, interrupted.iterations)
        assertTrue(interrupted.work > 0L)
        assertContentEquals(original, retained)
        assertEquals(1, resumed.iterations)
        assertTrue(assertNotNull(producer.multipliers(ExecutionControl.Never)).single() < 0.0)
    }

    @Test
    fun `restart preserves the trajectory when work is offered in slices`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 9L, cost = 1L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 3L)
        }.build(Sense.MINIMIZE)
        val first = assertNotNull(RestartedPdhg.open(model, ExecutionControl.Never, 1000L).producer)
        val second = assertNotNull(RestartedPdhg.open(model, ExecutionControl.Never, 1000L).producer)

        val total = first.advance(ExecutionControl.Never, 2000L, 32)
        val part = second.advance(ExecutionControl.Never, 16L * 10L, 32)
        val remainder = second.advance(ExecutionControl.Never, 2000L, 32 - part.iterations)

        assertTrue(total.restarts > 0)
        assertEquals(PdhgStop.WORK, part.stop)
        assertEquals(total.restarts, part.restarts + remainder.restarts)
        assertContentEquals(first.multipliers(ExecutionControl.Never), second.multipliers(ExecutionControl.Never))
    }

    @Test
    fun `a stopped restart keeps its pending decision`() {
        val model = LpBuilder().apply { addVar(0L, 1L) }.build(Sense.MINIMIZE)
        val producer = assertNotNull(RestartedPdhg.open(model, ExecutionControl.Never, 1000L).producer)
        producer.advance(ExecutionControl.Never, 1000L, 15)
        var polls = 0

        val interrupted = producer.advance(ExecutionControl { ++polls >= 8 }, 1000L, 1)
        val resumed = producer.advance(ExecutionControl.Never, 1000L, 1)

        assertEquals(PdhgStop.CANCELLED, interrupted.stop)
        assertEquals(0, interrupted.restarts)
        assertEquals(1, resumed.restarts)
    }
}
