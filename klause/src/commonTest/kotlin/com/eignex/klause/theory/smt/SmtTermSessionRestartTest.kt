package com.eignex.klause.theory.smt

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtTermSessionRestartTest {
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
