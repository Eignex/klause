package com.eignex.klause.theory.smt

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtTermSessionRestartTest {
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
        val policy = SmtSearchRestart(decisionBase = 4L, clauseGrowthLimit = 100) { clauses }
        policy.beginRun()

        repeat(50) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        assertFalse(policy.shouldRestart(4L))
        assertFalse(policy.shouldRestart(10_000L))

        repeat(20) {
            policy.recordConflict(lbd = 20, trailSize = 10)
        }
        assertTrue(policy.shouldRestart(1L))
        policy.onRestart()
        policy.beginRun()

        // Inside EMA's minimum conflict interval on a warmed-up solve, Luby does not force a restart.
        policy.recordConflict(lbd = 2, trailSize = 10)
        assertFalse(policy.shouldRestart(4L))
        assertFalse(policy.shouldRestart(10_000L))

        // Clause-growth reclamation ceiling still triggers if a run accumulates many clauses.
        clauses += 100
        assertTrue(policy.shouldRestart(1L))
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

    @Test
    fun `conflict free independent Boolean assertions solve within decision budget without replays`() {
        SmtTermSession(ExecutionControl.Never).use { smt ->
            val count = SmtTuning.LOW_CONFLICT_RESTART_DECISIONS.toInt() + 1
            val pairs = ArrayList<Pair<SmtTerm, SmtTerm>>(count)
            for (i in 0 until count) {
                val x = smt.declareConst("x_$i", SmtTermSort.Bool)
                val y = smt.declareConst("y_$i", SmtTermSort.Bool)
                smt.assertFormula(smt.or(listOf(x, y)))
                pairs.add(x to y)
            }

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat(maxDecisions = 8_194L))

            assertEquals(0L, smt.lastCheckRestarts)
            for ((x, y) in pairs) {
                assertTrue(sat.model.boolValue(x) || sat.model.boolValue(y))
            }
        }
    }

    @Test
    fun `lazy bitvector clause growth triggers restarts in low conflict SMT session`() {
        SmtTermSession(
            ExecutionControl.Never,
            recorder = null,
            eagerWordClauses = 0L,
            lowConflictClauseGrowth = 8,
        ).use { smt ->
            val flag = smt.declareConst("flag", SmtTermSort.Bool)
            val other = smt.declareConst("other", SmtTermSort.Bool)
            smt.assertFormula(smt.or(listOf(flag, other)))

            val bv8 = SmtTermSort.BitVector(8)
            val sums = ArrayList<Triple<SmtTerm, SmtTerm, SmtTerm>>()
            for (i in 0 until 12) {
                val a = smt.declareConst("a_$i", bv8)
                val b = smt.declareConst("b_$i", bv8)
                val sum = smt.bvFromLiterals(
                    smt.registerLazyBvOp(LazyBvOpKind.ADD, smt.bvLiterals(a), smt.bvLiterals(b)),
                )
                smt.assertFormula(smt.bvBits(sum)[0])
                sums.add(Triple(a, b, sum))
            }

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertTrue(smt.lastCheckConflicts < 50L)
            assertTrue(smt.lastCheckRestarts > 0L)
            for ((a, b, sum) in sums) {
                val av = sat.model.bitVectorValue(a).toInt(2)
                val bv = sat.model.bitVectorValue(b).toInt(2)
                val sv = sat.model.bitVectorValue(sum).toInt(2)
                assertEquals((av + bv) and 0xFF, sv)
                assertEquals(1, sv and 1)
            }
        }
    }
}
