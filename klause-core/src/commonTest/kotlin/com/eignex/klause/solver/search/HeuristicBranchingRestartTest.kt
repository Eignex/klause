package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class HeuristicBranchingRestartTest {
    @Test
    fun `EMA search restart should wait for warmup and trigger on LBD spike`() {
        val policy = EmaSearchRestart(
            fastAlpha = 0.5,
            slowAlpha = 0.05,
            restartMargin = 0.8,
            blockingFactor = 1.4,
            warmupConflicts = 4,
        )
        policy.beginRun()

        repeat(3) {
            policy.recordConflict(lbd = 2, trailSize = 10)
            assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
        }
        policy.recordConflict(lbd = 2, trailSize = 10)
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        policy.recordConflict(lbd = 10, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))

        policy.onRestart()
        policy.beginRun()
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
        repeat(3) {
            policy.recordConflict(lbd = 10, trailSize = 10)
            assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
        }
        policy.recordConflict(lbd = 10, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should block restarts on deep trails and clear on solution`() {
        val policy = EmaSearchRestart(
            fastAlpha = 0.5,
            slowAlpha = 0.05,
            restartMargin = 0.8,
            blockingFactor = 1.4,
            warmupConflicts = 2,
        )
        policy.beginRun()
        policy.recordConflict(lbd = 2, trailSize = 10)
        policy.recordConflict(lbd = 2, trailSize = 10)

        policy.recordConflict(lbd = 12, trailSize = 20)
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        policy.recordConflict(lbd = 12, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))

        policy.onSolution()
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should debias slow LBD after an outlier first conflict`() {
        val policy = EmaSearchRestart()
        policy.beginRun()

        policy.recordConflict(lbd = 100, trailSize = 10)
        repeat(100) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        repeat(20) {
            policy.recordConflict(lbd = 20, trailSize = 10)
        }
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should debias slow trail average after an outlier first conflict`() {
        val policy = EmaSearchRestart()
        policy.beginRun()

        policy.recordConflict(lbd = 2, trailSize = 1_000)
        repeat(99) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }

        repeat(5) {
            policy.recordConflict(lbd = 20, trailSize = 40)
        }
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        policy.recordConflict(lbd = 20, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should unblock after a sustained deeper trail plateau`() {
        val policy = EmaSearchRestart()
        policy.beginRun()

        repeat(2_000) {
            policy.recordConflict(lbd = 10, trailSize = 100)
        }
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        policy.recordConflict(lbd = 50, trailSize = 300)
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        var steps = 0
        while (steps < 200 && !policy.shouldRestart(decisionsThisRun = 1L)) {
            policy.recordConflict(lbd = 50, trailSize = 300)
            steps++
        }
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should reset fast LBD on restart`() {
        val policy = EmaSearchRestart(
            fastAlpha = 0.5,
            slowAlpha = 1.0 / 1_024.0,
            restartMargin = 0.8,
            blockingFactor = 1.4,
            warmupConflicts = 0,
        )
        policy.beginRun()

        repeat(30) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        repeat(5) {
            policy.recordConflict(lbd = 40, trailSize = 10)
        }
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))

        policy.onRestart()
        policy.beginRun()
        policy.recordConflict(lbd = 2, trailSize = 10)
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should preserve conflict interval across beginRun resumes`() {
        val policy = EmaSearchRestart(
            fastAlpha = 0.5,
            slowAlpha = 0.05,
            restartMargin = 0.8,
            blockingFactor = 1.4,
            warmupConflicts = 4,
        )
        policy.beginRun()

        repeat(3) {
            policy.recordConflict(lbd = 2, trailSize = 10)
            assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
        }

        policy.beginRun()
        policy.recordConflict(lbd = 20, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `Luby search restart should follow the Luby sequence scaled by base`() {
        val policy = LubySearchRestart(base = 3L)
        val expected = listOf(3L, 3L, 6L, 3L, 3L, 6L, 12L)

        for (budget in expected) {
            policy.beginRun()
            assertEquals(false, policy.shouldRestart(budget - 1L))
            assertEquals(true, policy.shouldRestart(budget))
            policy.onRestart()
        }
    }
}
