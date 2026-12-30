package com.eignex.klause.theory.smt

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SmtSearchRestartTest {
    @Test
    fun `low conflict restart policy triggers on clause growth without conflicts`() {
        var clauses = 10
        val policy = SmtSearchRestart(decisionBase = 1_000L, clauseGrowthLimit = 8) { clauses }
        policy.beginRun()

        clauses = 17
        assertFalse(policy.shouldRestart(1L))
        clauses = 18
        assertTrue(policy.shouldRestart(1L))

        policy.onRestart()
        policy.beginRun()
        assertFalse(policy.shouldRestart(1L))
        clauses = 25
        assertFalse(policy.shouldRestart(1L))
        clauses = 26
        assertTrue(policy.shouldRestart(1L))
    }

    @Test
    fun `low conflict restart policy follows Luby decision growth without stalling deep runs`() {
        var clauses = 0
        val policy = SmtSearchRestart(decisionBase = 4L, clauseGrowthLimit = 100) { clauses }
        policy.beginRun()

        clauses = 1
        assertFalse(policy.shouldRestart(3L))
        assertTrue(policy.shouldRestart(4L))
        policy.onRestart()
        policy.beginRun()

        clauses = 2
        assertFalse(policy.shouldRestart(3L))
        assertTrue(policy.shouldRestart(4L))
        policy.onRestart()
        policy.beginRun()

        clauses = 3
        assertFalse(policy.shouldRestart(7L))
        assertTrue(policy.shouldRestart(8L))
    }

    @Test
    fun `low conflict restart policy skips decision restarts when prefix is unchanged`() {
        var clauses = 10
        val policy = SmtSearchRestart(decisionBase = 4L, clauseGrowthLimit = 100) { clauses }
        policy.beginRun()

        assertFalse(policy.shouldRestart(4L))
        assertFalse(policy.shouldRestart(1_000L))

        // Exposing a new lemma re-enables the decision restart immediately once past the budget.
        clauses = 11
        assertTrue(policy.shouldRestart(4L))
        policy.onRestart()
        policy.beginRun()

        assertFalse(policy.shouldRestart(4L))
        // A low-conflict run below EMA warmup still restarts on the Luby decision schedule.
        policy.recordConflict(lbd = 2, trailSize = 8)
        assertFalse(policy.shouldRestart(3L))
        assertTrue(policy.shouldRestart(4L))
    }

    @Test
    fun `SMT restart policy defers conflict-heavy runs to EMA once warmed up`() {
        var clauses = 10
        val policy = SmtSearchRestart(decisionBase = 100L, clauseGrowthLimit = 100) { clauses }
        policy.beginRun()

        repeat(100) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        assertFalse(policy.shouldRestart(100L))
        assertFalse(policy.shouldRestart(10_000L))

        repeat(20) {
            policy.recordConflict(lbd = 20, trailSize = 10)
        }
        assertTrue(policy.shouldRestart(50L))
        policy.onRestart()
        policy.beginRun()

        // On a conflict-heavy solve, active conflicts inside EMA's per-run warmup still defer to EMA.
        assertFalse(policy.shouldRestart(60L))
        policy.recordConflict(lbd = 2, trailSize = 10)
        assertFalse(policy.shouldRestart(100L))
        assertFalse(policy.shouldRestart(159L))

        // Clause-growth reclamation ceiling still triggers if a run accumulates many clauses.
        clauses += 100
        assertTrue(policy.shouldRestart(159L))
    }

    @Test
    fun `SMT restart policy breaks a conflict-free stall after a conflict on a warmed-up solve`() {
        var clauses = 10
        val policy = SmtSearchRestart(decisionBase = 100L, clauseGrowthLimit = 100) { clauses }
        policy.beginRun()

        repeat(100) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        repeat(20) {
            policy.recordConflict(lbd = 20, trailSize = 10)
        }
        assertTrue(policy.shouldRestart(50L))
        policy.onRestart()
        policy.beginRun()

        assertFalse(policy.shouldRestart(20L))
        policy.recordConflict(lbd = 2, trailSize = 10)
        assertFalse(policy.shouldRestart(119L))
        assertTrue(policy.shouldRestart(120L))
    }

    @Test
    fun `SMT restart policy keeps Luby decision restarts for sparse-conflict solves after EMA warmup`() {
        var clauses = 10
        val policy = SmtSearchRestart(decisionBase = 100L, clauseGrowthLimit = 100) { clauses }
        policy.beginRun()

        // Warm up EMA across sparse-conflict Luby runs (far above decisionBase / warmupConflicts).
        repeat(50) {
            policy.recordConflict(lbd = 2, trailSize = 10)
            if (policy.shouldRestart(10_000L)) {
                policy.onRestart()
                policy.beginRun()
            }
        }

        // Unchanged conflict-free prefix still skips decision restarts after EMA warmup.
        assertFalse(policy.shouldRestart(100_000L))

        // Even right after a conflict, a sparse-conflict solve below per-run EMA warmup stays on Luby.
        assertFalse(policy.shouldRestart(99L))
        policy.recordConflict(lbd = 2, trailSize = 10)
        assertTrue(policy.shouldRestart(100L))
        policy.onRestart()
        policy.beginRun()

        // Reaching per-run EMA warmup on a single run hands control back to EMA.
        repeat(50) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        assertFalse(policy.shouldRestart(100_000L))
    }

    @Test
    fun `SMT restart policy keeps decision restarts for zero-conflict lemma runs after EMA warmup`() {
        var clauses = 10
        val policy = SmtSearchRestart(decisionBase = 4L, clauseGrowthLimit = 100) { clauses }
        policy.beginRun()

        repeat(50) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        repeat(20) {
            policy.recordConflict(lbd = 20, trailSize = 10)
        }
        assertTrue(policy.shouldRestart(1L))
        policy.onRestart()
        policy.beginRun()

        assertFalse(policy.shouldRestart(100L))
        clauses++
        assertFalse(policy.shouldRestart(3L))
        assertTrue(policy.shouldRestart(4L))
    }
}
