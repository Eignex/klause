package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SearchCandidateHintsTest {

    @Test
    fun `caller preferences should precede component fallback and keep the complement`() {
        for (preferred in listOf(false, true)) {
            val caller = prefer(preferred)
            val component = prefer(!preferred, true)
            val hints = caller.followedBy(component)
            val commits = CommitRecorder()
            val session = SearchSession(emptyList())
            val run = session.openRun(1, observer = commits, candidateHints = hints)

            assertIs<SearchRunEvent.Satisfied>(run.next())
            assertIs<SearchRunEvent.Satisfied>(run.next())
            assertIs<SearchRunEvent.Exhausted>(run.next())

            assertEquals(listOf(literal(0, preferred), literal(0, !preferred)), commits.literals)
            assertEquals(true, hints.preferredBool(1))
        }
    }

    @Test
    fun `propagation should override a hint before its split is reached`() {
        val commits = CommitRecorder()
        val session = SearchSession(
            listOf(ClauseSearchComponent(listOf(Clause(intArrayOf(literal(0, false)))))),
        )
        val run = session.openRun(
            numBoolVars = 1,
            observer = commits,
            candidateHints = prefer(true),
        )

        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(false, session.boolValue(0))
        assertEquals(emptyList<Int>(), commits.literals)
    }

    @Test
    fun `a hint should still order splits after a restart`() {
        val commits = CommitRecorder()
        val session = SearchSession(emptyList())
        val run = session.openRun(
            numBoolVars = 2,
            params = SearchSolveParams(restart = OneShotRestart()),
            observer = commits,
            candidateHints = prefer(true, true),
        )

        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(listOf(literal(0, true), literal(0, true), literal(1, true)), commits.literals)
    }

    @Test
    fun `a split that is not one Boolean variable should keep its delegate order`() {
        val split = listOf(SearchDecision.IntAtMost(0, 1), SearchDecision.IntAtLeast(0, 2))
        val branching = HintedBooleanBranching(BooleanBranching { split }) { true }

        assertEquals(split, branching.alternatives(SearchSession(emptyList())))
    }

    private fun prefer(vararg polarity: Boolean) = SearchCandidateHints { polarity.getOrNull(it) }

    private fun literal(variable: Int, value: Boolean): Int = (variable shl 1) or if (value) 0 else 1

    private class OneShotRestart : SearchRestartPolicy {
        private var fired = false

        override fun shouldRestart(decisionsThisRun: Long): Boolean = !fired

        override fun onRestart() {
            fired = true
        }
    }

    private class CommitRecorder : SearchRunObserver {
        val literals = ArrayList<Int>()

        override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
            if (decision is SearchDecision.Bool) literals.add(decision.literal)
        }
    }
}
