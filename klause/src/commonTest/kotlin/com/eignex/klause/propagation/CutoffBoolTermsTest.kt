package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class CutoffBoolTermsTest {
    @Test
    fun `a cutoff conflict leaves out a lower-level term its overshoot covers`() {
        for (native in listOf(false, true)) {
            val clauses = listOf(Clause(intArrayOf(Lit.make(2, true), Lit.make(1, false))))
            val session = PropagationSession(Problem(3, 0, emptyArray(), clauses), nativeSat = native)
            session.holdObjectiveCutoff(longArrayOf(1, 5, 5), longArrayOf())
            session.tightenObjectiveCutoff(bigIntOf(6))
            session.pinBool(0, true)

            val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(1, true))

            val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause, "native=$native")
            assertEquals(listOf(Lit.make(1, false)), learned.literals.toList(), "native=$native")
        }
    }
}
