package com.eignex.klause.localsearch.schedule

import com.eignex.util.collections.IntSwapSet
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class WeightScheduleTest {

    @Test
    fun `stall cadence should bump only after the configured number of non-improving steps`() {
        val ws = WeightSchedule(bumpAfter = 3, increment = 1.0) // relaxKeep 1.0 → no relax
        val w = doubleArrayOf(0.0)
        val base = doubleArrayOf(0.0)
        val rng = Random(0)
        val violated = IntSwapSet(1).apply { add(0) }
        for (step in 0L..2L) {
            ws.observeStep(step, 10L)
            ws.applyTo(w, base, violated, rng)
        }
        assertEquals(0.0, w[0], 1e-12) // 2 stalled steps < bumpAfter
        ws.observeStep(3L, 10L)
        ws.applyTo(w, base, violated, rng)
        assertEquals(1.0, w[0], 1e-12) // 3rd stalled step triggers the bump
    }

    @Test
    fun `a pending bump should use current violations once after a swap removal`() {
        val schedule = WeightSchedule.feasibilityJump(weightDecay = 0.5)
        val weights = doubleArrayOf(3.0, 3.0, 3.0)
        val base = doubleArrayOf(1.0, 1.0, 1.0)
        val violated = IntSwapSet(3).apply {
            add(0)
            add(1)
            add(2)
        }
        val rng = Random(7)
        schedule.observeStep(0, 2)
        schedule.observeStep(1, 2)
        violated.remove(0)
        val order = violated.toIntArray()

        schedule.applyTo(weights, base, violated, rng)
        schedule.applyTo(weights, base, violated, rng)

        assertContentEquals(doubleArrayOf(2.0, 3.0, 3.0), weights)
        assertContentEquals(order, violated.toIntArray())
    }

    @Test
    fun `integer cost drops should take precedence over fractional increases`() {
        val ws = WeightSchedule(bumpAfter = 1)
        val w = doubleArrayOf(1.0)
        val cost = 9007199254740993L
        ws.observeStep(0L, cost, 0.0)

        ws.observeStep(1L, cost - 1, 0.9)
        ws.applyTo(w, doubleArrayOf(1.0), IntSwapSet(1).apply { add(0) }, Random(0))

        assertEquals(1.0, w[0])
    }

    @Test
    fun `fractional feedback should re-anchor on restart`() {
        val ws = WeightSchedule(bumpAfter = 1)
        val w = doubleArrayOf(1.0)
        ws.observeStep(4L, 23L, 0.1)
        ws.observeStep(0L, 23L, 0.9)

        ws.observeStep(1L, 23L, 0.8)
        ws.applyTo(w, doubleArrayOf(1.0), IntSwapSet(1).apply { add(0) }, Random(0))

        assertEquals(1.0, w[0])
    }

    @Test
    fun `a rewound step should re-anchor the trackers without bumping`() {
        val ws = WeightSchedule(bumpAfter = 1, increment = 1.0)
        val w = doubleArrayOf(0.0)
        val base = doubleArrayOf(0.0)
        val rng = Random(0)
        val violated = IntSwapSet(1).apply { add(0) }
        ws.observeStep(0L, 10L)
        ws.applyTo(w, base, violated, rng)
        ws.observeStep(5L, 10L)
        ws.applyTo(w, base, violated, rng) // bumps (stalled)
        val afterBump = w[0]
        assertTrue(afterBump > 0.0)
        // Restart: step rewinds below the last seen step. The trackers re-anchor; no bump this step.
        ws.observeStep(0L, 8L)
        ws.applyTo(w, base, violated, rng)
        assertEquals(afterBump, w[0], 1e-12)
    }
}
