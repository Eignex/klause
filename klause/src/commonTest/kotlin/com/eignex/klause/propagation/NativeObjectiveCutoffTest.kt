package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NativeObjectiveCutoffTest {
    private fun nativeSession(numBoolVars: Int, vararg clauses: Clause, pbLearning: Boolean = false) =
        PropagationSession(
            Problem(numBoolVars, 0, emptyArray(), clauses.toList()), nativeSat = true, pbLearning = pbLearning,
        ).also { assertTrue(it.usesNativeSat) }

    @Test
    fun `a conflict through the cutoff learns the negated decision that caused it`() {
        for (pbLearning in listOf(false, true)) {
            val clause = Clause(intArrayOf(Lit.make(1, true), Lit.make(0, false)))
            val session = nativeSession(2, clause, pbLearning = pbLearning)
            session.holdObjectiveCutoff(longArrayOf(3, 3), longArrayOf())
            session.tightenObjectiveCutoff(bigIntOf(4))

            val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

            val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause, "pb=$pbLearning")
            assertEquals(listOf(Lit.make(0, false)), learned.literals.toList(), "pb=$pbLearning")
        }
    }

    @Test
    fun `a term pinned past the slack gives analysis a reason to resolve through`() {
        val session = nativeSession(
            4,
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false), Lit.make(3, false))),
        )
        session.holdObjectiveCutoff(longArrayOf(3, 3, 0, 0), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(4))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
        assertEquals(listOf(Lit.make(0, false)), learned.literals.toList())
    }

    @Test
    fun `a root tightening pins each term heavier than the slack`() {
        val session = nativeSession(3, Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))))
        session.holdObjectiveCutoff(longArrayOf(4, 1, 1), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(5))

        assertIs<PropagationResult.Implied>(session.tightenObjectiveCutoff(bigIntOf(2)))

        assertEquals(false, session.boolValue(0))
        assertNull(session.boolValue(1))
    }

    @Test
    fun `a root tightening below every assignment proves the root infeasible`() {
        val session = nativeSession(2, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))
        session.holdObjectiveCutoff(longArrayOf(2, 3), longArrayOf())

        assertIs<PropagationResult.Unsat>(session.tightenObjectiveCutoff(bigIntOf(1)))
    }

    @Test
    fun `a direct or indirect native cutoff conflict under a binding should step back without learning`() {
        val direct = nativeSession(3, Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))))
        direct.holdObjectiveCutoff(longArrayOf(1, 3, 3), longArrayOf())
        direct.pinBool(0, true)
        direct.beginBindingScope(direct.decisionLevel)
        direct.tightenObjectiveCutoff(bigIntOf(5))

        val directConflict = assertIs<PropagationResult.Unsat>(direct.pinBool(2, true))

        assertNull(directConflict.learnedClause)

        val indirect = nativeSession(
            5,
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(3, false), Lit.make(4, false))),
        )
        indirect.holdObjectiveCutoff(longArrayOf(1, 3, 3, 0, 0), longArrayOf())
        indirect.pinBool(0, true)
        indirect.beginBindingScope(indirect.decisionLevel)
        indirect.tightenObjectiveCutoff(bigIntOf(5))

        val indirectConflict = assertIs<PropagationResult.Unsat>(indirect.pinBool(1, true))

        assertIs<ConflictAnalyzer.AnalysisResult.NotApplicable>(indirectConflict.learnedClause)
    }
}
