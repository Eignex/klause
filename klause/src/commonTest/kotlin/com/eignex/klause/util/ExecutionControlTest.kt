package com.eignex.klause.util

import com.eignex.klause.presolve.PresolveBudget
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.hours
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.minutes
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class ExecutionControlTest {
    private fun observedStop(observations: MutableList<Int>, id: Int) = ExecutionControl {
        observations.add(id)
        false
    }

    @Test
    fun `retaining a wrapped containing sequence should preserve its observation order once`() {
        val observations = ArrayList<Int>()
        val first = observedStop(observations, 1)
        val second = observedStop(observations, 2)
        val containing = (first or second).withBoundedPolling()

        assertFalse(containing.includingStop(first or second)())

        assertEquals(listOf(1, 2), observations)
    }

    @Test
    fun `a scope join should retain a new deadline after its covered stop prefix`() {
        val clock = TestTimeSource()
        var observations = 0
        val predicate = ExecutionControl {
            observations++
            false
        }
        val containing = object : ExecutionControl(predicate) {
            override val containingStop get() = predicate
        }
        val joined = containing.includingStop(predicate or ExecutionControl.until(clock.markNow() + 1.seconds))

        assertFalse(joined())
        assertEquals(1, observations)
        clock += 1.seconds

        assertTrue(joined())
    }

    @Test
    fun `an adapted accounting owner should not imply stop containment`() {
        val predicate = ExecutionControl { true }
        val adapted = object : ExecutionControl(predicate) {
            override fun isCancelled() = false
        }

        assertTrue(adapted.includingStop(predicate)())
    }

    @Test
    fun `a containing scope should retain the tighter admission bound of an accounting view`() {
        val budget = PresolveBudget(100)
        val stop = ExecutionControl { false }
        val containing = stop.withAccounting(budget.slice(80))
        val bounded = stop.withAccounting(budget.slice(10))
        val combined = containing.includingStop(bounded)

        val granted = assertNotNull(assertNotNull(combined.admission).reserve(100))
        granted.settle(granted.capacity)

        assertEquals(10, granted.capacity)
        assertEquals(10L, budget.spent())
    }

    @Test
    fun `adding a metered stop should retain an unbound accounting owner`() {
        var work = 0L
        val owner = ExecutionControl(Cancellation { work >= 7L }, WorkMeter { work += it })
        val combined = ExecutionControl.Never or owner

        combined.charge(7L)

        assertNull(combined.accounting)
        assertEquals(0L, work)
        owner.charge(7L)
        assertTrue(combined())
    }

    @Test
    fun `adjacent monotonic deadlines should stop before following predicates`() {
        for (reverse in listOf(false, true)) {
            val future = ExecutionControl.after(10.minutes)
            val expired = ExecutionControl.after((-10).minutes)
            val clocks = if (reverse) expired or future else future or expired
            val visited = ArrayList<Int>()
            val token = (
                ExecutionControl {
                    visited += 1
                    false
                } or clocks
                ) or ExecutionControl {
                visited += 2
                false
            }

            assertTrue(token())

            assertEquals(listOf(1), visited)
        }
    }

    @Test
    fun `adjacent monotonic deadlines should retain the earliest deadline snapshot`() {
        for (reverse in listOf(false, true)) {
            val early = ExecutionControl.after(1.minutes)
            val late = ExecutionControl.after(2.minutes)

            val token = if (reverse) late or early else early or late

            assertEquals(early.deadline(), token.deadline())
        }
    }

    @Test
    fun `both polling surfaces should observe rearmed adapter deadlines`() {
        for (direct in listOf(false, true)) {
            val clock = TestTimeSource()
            var deadline = clock.markNow() + 2.seconds
            val token = cancelledWhen({ deadline }) { deadline.hasPassedNow() }
            val read = if (direct) token::isCancelled else token::invoke
            assertFalse(read())

            deadline = clock.markNow() + 4.seconds
            clock += 3.seconds

            assertEquals(deadline, token.deadline())
            assertFalse(read())
            clock += 1.seconds
            assertTrue(read())
        }
    }

    @Test
    fun `both polling surfaces should observe external cancellation`() {
        for (direct in listOf(false, true)) {
            var stopped = false
            val token = (ExecutionControl { stopped } or ExecutionControl.Never) or ExecutionControl { false }
            val read = if (direct) token::isCancelled else token::invoke
            assertFalse(read())

            stopped = true

            assertTrue(read())
        }
    }

    @Test
    fun `nested or compositions should preserve predicate order and short circuiting`() {
        val visited = ArrayList<Int>()
        var stopped = false
        val first = ExecutionControl {
            visited += 1
            false
        }
        val second = ExecutionControl {
            visited += 2
            stopped
        }
        val third = ExecutionControl {
            visited += 3
            false
        }
        val fourth = ExecutionControl {
            visited += 4
            false
        }
        val token = (first or second) or (third or fourth)

        assertFalse(token())
        assertEquals(listOf(1, 2, 3, 4), visited)
        visited.clear()
        stopped = true
        assertTrue(token())
        assertEquals(listOf(1, 2), visited)
    }

    @Test
    fun `nested or compositions should retain a deadline snapshot while adapters remain live`() {
        val clock = TestTimeSource()
        val first = clock.markNow() + 2.seconds
        var deadline = first
        val dynamic = cancelledWhen({ deadline }) { deadline.hasPassedNow() }
        val token = (ExecutionControl.Never or dynamic) or ExecutionControl.until(clock.markNow() + 5.seconds)
        deadline = clock.markNow() + 4.seconds

        assertEquals(first, token.deadline())
        clock += 3.seconds
        assertFalse(token())
        clock += 1.seconds
        assertTrue(token())
    }

    @Test
    fun `or composition should leave and predicate semantics intact`() {
        var external = false
        val token = ((ExecutionControl { external } and ExecutionControl { false }) or ExecutionControl.Never) or
            ExecutionControl { external }

        assertFalse(token())
        external = true
        assertTrue(token())
    }

    @Test
    fun `predicate token should report its current deadline`() {
        val first = TestTimeSource().markNow() + 1.hours
        var current: ComparableTimeMark = first
        val token = cancelledWhen({ current }) { false }

        assertEquals(first, token.deadline())
        current = first + 1.hours
        assertEquals(first + 1.hours, token.deadline())
        assertTrue(assertNotNull(token.shorten(0.5).deadline()) < first + 1.hours)
    }

    @Test
    fun `shorten should move the deadline earlier and leave deadline-less tokens untouched`() {
        val full = ExecutionControl.after(100.seconds)
        val short = full.shorten(0.1)
        assertTrue(short.deadline()!! < full.deadline()!!)
        val bare = ExecutionControl.Never.shorten(0.1)
        assertNull(bare.deadline())
        assertFalse(bare.isCancelled())
    }

    @Test
    fun `shortening a deadline on a test clock should cut its remaining time by the fraction`() {
        val clock = TestTimeSource()
        val start = clock.markNow()

        val shortened = ExecutionControl.until(start + 10.seconds).shorten(0.25)

        assertEquals(start + 2500.milliseconds, shortened.deadline())
    }
}
