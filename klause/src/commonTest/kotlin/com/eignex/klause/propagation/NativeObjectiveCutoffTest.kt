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

    @Test
    fun `a direct cutoff conflict with PB learning should derive a PB row combining resolved weights`() {
        // Cutoff: x1 + x2 + x3 + x4 + x5 <= 2 (so at least 3 of {¬x1..¬x5} must hold).
        // Clauses: d -> x2 and d -> x3 (so setting d=true falsifies both ¬x2 and ¬x3).
        // At level 1: x1=true (slack 1). At level 2: d=true forces x2=true and x3=true -> conflict.
        // Cutting planes merges ¬x2 and ¬x3 onto ¬d with weight 2: 2·¬d + ¬x1 + ¬x4 + ¬x5 >= 3,
        // asserting ¬d=true at level 1 and pruning on any other single off term too.
        val session = nativeSession(
            6,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
            pbLearning = true,
        )
        session.holdObjectiveCutoff(longArrayOf(0, 1, 1, 1, 1, 1), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(2))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(1, learned.backjumpLevel)
        assertTrue(learned.asserting)
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertEquals(false, session.boolValue(0))
        // Backtracking to root and setting a different objective term (x4=true) still forces d=false via the PB row.
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(4, true))
        assertEquals(false, session.boolValue(0))
    }

    @Test
    fun `an indirect conflict through a cutoff pin with PB learning should derive a PB row`() {
        // Cutoff: x1 + x2 + x3 + x4 + x5 <= 2.
        // Level 1: x1=true (slack 1). Level 2: d=true forces x2=true (slack 0 -> cutoff pins x3=x4=x5=false),
        // and hard clause (¬d ∨ x3) conflicts with the cutoff pin x3=false.
        val session = nativeSession(
            6,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
            pbLearning = true,
        )
        session.holdObjectiveCutoff(longArrayOf(0, 2, 2, 2, 2, 2), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(4))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertEquals(false, session.boolValue(0))
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(5, true))
        assertEquals(false, session.boolValue(0))
    }

    @Test
    fun `general lane Boolean-only cutoff with PB learning should derive a PB row`() {
        val session = PropagationSession(
            Problem(
                6, 0, emptyArray(),
                listOf(
                    Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
                    Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
                ),
            ),
            nativeSat = false,
            pbLearning = true,
        )
        session.holdObjectiveCutoff(longArrayOf(0, 1, 1, 1, 1, 1), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(2))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(1, learned.backjumpLevel)
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertEquals(false, session.boolValue(0))
    }

    @Test
    fun `resolving a cutoff pin after a later cutoff term was resolved should stay asserting`() {
        // Cutoff: x1 + x2 + x3 + x4 + x5 <= 2 (all weight 1).
        // Level 1: x1 = true (slack 1).
        // Level 2: decision d=true forces x2=true (slack 0 -> cutoff pins x3=false, x4=false, x5=false);
        // x3=false forces x6=true via (x3 ∨ x6), and (¬d ∨ ¬x6 ∨ x5) conflicts after x5=false is pinned.
        // Resolving backward hits x6, then x3 (cutoff pin), while x2 was already false before x3 and x5 was
        // pinned by the cutoff; with another term y falsified *after* a cutoff pin via a clause, post-pin weakening
        // avoids re-introducing already-resolved variables.
        val session = nativeSession(
            8,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(6, true))),
            Clause(intArrayOf(Lit.make(6, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(7, false), Lit.make(4, true))),
            pbLearning = true,
        )
        // Weights: x1=2, x2=2, x3=2, x4=2, x5=2, x7=1; limit=4.
        // Level 1: x1=true (penalty 2, slack 2).
        // Level 2: d=true -> x2=true (penalty 4, slack 0 -> cutoff pins x3=false, x4=false, x5=false, x7=false?
        // Weight x7=1 > 0 so x7 is also pinned false -> conflicts with x6 -> x7=true!).
        // Make x7 weight 1, limit 5: x1=2, x2=2 -> penalty 4, slack 1 -> cutoff pins x3=x4=x5=false (w=2 > 1),
        // leaves x7 (w=1 <= 1) open! Then x3=false -> x6=true -> x7=true (penalty 5, slack 0), and
        // (¬d ∨ ¬x7 ∨ x4) conflicts with x4=false! Here x7 was falsified *after* cutoff pinned x3 and x4!
        session.holdObjectiveCutoff(longArrayOf(0, 2, 2, 2, 2, 2, 0, 1), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(5))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertTrue(learned.asserting)
        assertEquals(1, learned.backjumpLevel)
    }

    @Test
    fun `a dense unit-weight cutoff conflict without weight merging should collapse to a compact clause`() {
        // Cutoff over 78 unit-weight terms tightened from 3 to 2 after three terms are already true (one at level 3).
        // With no weight merging and no slack-limit tightening, weakening collapses the 78-term row to a 3-literal clause.
        val totalVars = 80
        val session = nativeSession(
            totalVars,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            pbLearning = true,
        )
        val weights = LongArray(totalVars) { if (it >= 2) 1L else 0L }
        session.holdObjectiveCutoff(weights, longArrayOf())
        assertIs<PropagationResult.Implied>(session.tightenObjectiveCutoff(bigIntOf(3)))
        assertIs<PropagationResult.Implied>(session.pinBool(2, true))
        assertIs<PropagationResult.Implied>(session.pinBool(3, true))
        assertIs<PropagationResult.Implied>(session.pinBool(4, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.tightenObjectiveCutoff(bigIntOf(2)))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
        assertEquals(3, learned.literals.size)
        assertEquals(2, learned.backjumpLevel)
    }

    @Test
    fun `a dense cutoff conflict with merged weight should weaken excess non-falsified terms`() {
        val totalVars = 100
        val session = nativeSession(
            totalVars,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
            pbLearning = true,
        )
        val weights = LongArray(totalVars) { if (it == 0) 0L else 1L }
        session.holdObjectiveCutoff(weights, longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(2))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        for (v in 10 until 60) assertIs<PropagationResult.Implied>(session.pinBool(v, false))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertTrue(learned.asserting)
        assertEquals(1, learned.backjumpLevel)
        assertTrue(learned.literals.size <= 4, "expected compact PB row, got ${learned.literals.size}")
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertEquals(false, session.boolValue(0))
    }

    @Test
    fun `a weighted cutoff conflict should fold root terms and weaken sub-scale and excess terms`() {
        // Variable 0 = decision, 1..4 = heavy weight-10 terms, 5 = root-fixed true weight-10 term,
        // 6 = falsified weight-1 excess term, 7..56 = unassigned weight-1 noise terms.
        // Bound 35 with root-fixed x5=true leaves effective limit 25.
        // Level 1: x1=true (10), x6=true (1). Level 2: x0=true -> x2=true (10), x3=true (10) -> penalty 31 > 25.
        val totalVars = 57
        val session = nativeSession(
            totalVars,
            Clause(intArrayOf(Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
            pbLearning = true,
        )
        val weights = LongArray(totalVars) { v ->
            when {
                v == 0 -> 0L
                v in 1..5 -> 10L
                else -> 1L
            }
        }
        session.holdObjectiveCutoff(weights, longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(35))
        assertIs<PropagationResult.Implied>(session.pinBool(6, true))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(2, learned.backjumpLevel)
        assertTrue(learned.literals.none { Lit.variable(it) == 5 || Lit.variable(it) == 6 })
        assertTrue(learned.literals.size < 25, "expected weakened row, got ${learned.literals.size}")
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertIs<PropagationResult.Implied>(session.pinBool(4, true))
        assertEquals(false, session.boolValue(0))
    }

    @Test
    fun `a cutoff conflict that tightens the slack limit via multi-literal cancellation should keep its PB row`() {
        // Cutoff: x0 + x1 + x2 + x3 + x4 + x5 <= 2 (limit 2). Hard clause: (x0 v x1 v x2).
        // Level 1: x3=true (slack 1). Level 2: x4=true (slack 0 -> cutoff pins x0=x1=x2=x5=false -> clause conflict).
        // Resolving cancels x0, x1, x2 together, tightening the limit to 1: ¬x3 + ¬x4 + ¬x5 >= 2.
        val session = nativeSession(
            6,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
            pbLearning = true,
        )
        session.holdObjectiveCutoff(longArrayOf(1, 1, 1, 1, 1, 1), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(2))
        assertIs<PropagationResult.Implied>(session.pinBool(3, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(4, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(3, learned.literals.size)
        assertEquals(1, learned.backjumpLevel)
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertIs<PropagationResult.Implied>(session.pinBool(5, true))
        assertEquals(false, session.boolValue(3))
        assertEquals(false, session.boolValue(4))
    }

    @Test
    fun `weakening satisfied non-falsified terms should drop satisfied noise without collapsing active weighted rows`() {
        val session = nativeSession(
            6,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
            pbLearning = true,
        )
        session.holdObjectiveCutoff(longArrayOf(0, 1, 1, 1, 1, 1), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(2))
        assertIs<PropagationResult.Implied>(session.pinBool(4, false))
        assertIs<PropagationResult.Implied>(session.pinBool(5, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
        assertEquals(3, learned.backjumpLevel)
        assertEquals(2, learned.literals.size)
    }

    @Test
    fun `weakening lighter unassigned cutoff terms should preserve the weighted PB degree`() {
        val session = nativeSession(
            9,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
            pbLearning = true,
        )
        session.holdObjectiveCutoff(longArrayOf(0, 10, 10, 10, 4, 4, 4, 4, 4), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(25))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(1, learned.backjumpLevel)
        assertEquals(6, learned.literals.size)
        assertEquals(11L, learned.compactDegree)
    }
}
