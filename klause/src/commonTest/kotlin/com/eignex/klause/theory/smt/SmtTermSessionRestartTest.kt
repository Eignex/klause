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
        val policy = SmtSearchRestart(decisionBase = 4L, clauseGrowthLimit = 100) { 0 }
        policy.beginRun()

        assertFalse(policy.shouldRestart(3L))
        assertTrue(policy.shouldRestart(4L))
        policy.onRestart()
        policy.beginRun()

        assertFalse(policy.shouldRestart(3L))
        assertTrue(policy.shouldRestart(4L))
        policy.onRestart()
        policy.beginRun()

        assertFalse(policy.shouldRestart(7L))
        assertTrue(policy.shouldRestart(8L))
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
