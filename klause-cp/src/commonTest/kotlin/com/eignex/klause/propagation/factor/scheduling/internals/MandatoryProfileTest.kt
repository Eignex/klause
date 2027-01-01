package com.eignex.klause.propagation.factor.scheduling.internals

import com.eignex.klause.propagation.FinitePropagationInterrupted
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class MandatoryProfileTest {
    @Test
    fun `adjacent tasks should exchange capacity without a transient overload`() {
        val profile = MandatoryProfile()
        profile.addTask(5, 5, 3, 3)
        profile.addTask(-2, -2, 7, 2)

        assertTrue(profile.build(3))
        assertEquals(3L, profile.maxLevel)
        assertEquals(2L, profile.maxLevelOver(-2, 5))
        assertEquals(3L, profile.maxLevelOver(5, 8))
    }

    @Test
    fun `a smaller pass after overload should ignore every previous event and segment`() {
        val scratch = SchedulingScratch()
        val first = scratch.profile(12)
        for (i in 11 downTo 0) first.addTask(i.toLong(), i.toLong(), 3, 1)
        assertFalse(first.build(2))
        assertEquals(2L, first.overloadTime)

        val next = scratch.profile(1)
        next.addTask(20, 20, 5, 1)

        assertTrue(next.build(1))
        assertEquals(0L, next.maxLevelOver(0, 14))
        assertEquals(1L, next.maxLevelOver(20, 25))
    }

    @Test
    fun `profile jumps should step past wide overloaded segments in both directions`() {
        val profile = MandatoryProfile()
        profile.addTask(10L, 10L, 1_000_000L, 2L)
        profile.addTask(1_000_015L, 1_000_015L, 500_000L, 2L)
        assertTrue(profile.build(3L))

        var steps = 0
        assertTrue(
            profile.earliestFeasibleStart(
                start = 0L,
                maxStart = 2_000_000L,
                d = 12L,
                r = 2L,
                cap = 3L,
                ownsMandatory = false,
                lstI = 0L,
                ectI = 0L,
            ) { steps++ },
        )
        assertEquals(1_500_015L, profile.shavedBound)
        assertTrue(steps <= 4, "expected segment-jump stepping, took $steps")

        steps = 0
        assertTrue(
            profile.latestFeasibleStart(
                maxStart = 1_500_000L,
                minStart = -100L,
                d = 12L,
                r = 2L,
                cap = 3L,
                ownsMandatory = false,
                lstI = 0L,
                ectI = 0L,
            ) { steps++ },
        )
        assertEquals(-2L, profile.shavedBound)
        assertTrue(steps <= 4, "expected segment-jump stepping, took $steps")
    }

    @Test
    fun `profile jumps should discount a task own compulsory part and report blocked windows`() {
        val profile = MandatoryProfile()
        profile.addTask(10L, 8L, 6L, 2L) // compulsory [10, 14)
        profile.addTask(14L, 14L, 4L, 2L) // compulsory [14, 18)
        assertTrue(profile.build(3L))

        assertTrue(
            profile.earliestFeasibleStart(
                start = 8L,
                maxStart = 10L,
                d = 6L,
                r = 2L,
                cap = 3L,
                ownsMandatory = true,
                lstI = 10L,
                ectI = 14L,
            ) { },
        )
        assertEquals(8L, profile.shavedBound)

        assertFalse(
            profile.latestFeasibleStart(
                maxStart = 16L,
                minStart = 12L,
                d = 6L,
                r = 2L,
                cap = 3L,
                ownsMandatory = false,
                lstI = 0L,
                ectI = 0L,
            ) { },
        )
    }

    @Test
    fun `repeated wide peak queries should scale logarithmically and resume under bounded grants`() {
        val m = 256
        val profile = MandatoryProfile()
        for (i in 0 until m) {
            profile.addTask(i.toLong(), i.toLong(), 1L, (i % 17 + 1).toLong())
        }
        assertTrue(profile.build(100L))
        assertEquals(m, profile.segCount)

        var grants = 0
        var resumedPeak = -1L
        while (grants < 64) {
            grants++
            var remaining = 16
            try {
                resumedPeak = profile.maxLevelOver(0L, m.toLong()) {
                    if (remaining == 0) throw FinitePropagationInterrupted()
                    remaining--
                }
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(grants > 1, "expected multiple grants to exercise resumable tree build")
        assertEquals(17L, resumedPeak)

        var queryGrants = 0
        var queryPeak = -1L
        while (queryGrants < 16) {
            queryGrants++
            var remaining = 2
            try {
                queryPeak = profile.maxLevelOver(1L, (m - 1).toLong()) {
                    if (remaining == 0) throw FinitePropagationInterrupted()
                    remaining--
                }
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(queryGrants > 1, "expected multiple grants to exercise resumable tree query")
        assertEquals(17L, queryPeak)

        var steps = 0
        repeat(m) {
            assertEquals(17L, profile.maxLevelOver(0L, m.toLong()) { steps++ })
        }

        assertTrue(steps < m * 20, "expected O(m log m) steps for $m wide queries, got $steps")
    }
}
