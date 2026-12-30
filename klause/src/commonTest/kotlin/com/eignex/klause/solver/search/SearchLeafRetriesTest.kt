package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SearchLeafRetriesTest {
    @Test
    fun `an already retained prefix should remain admitted at the retention limit`() {
        val session = SearchSession(emptyList())
        session.initialize()
        session.push(SearchDecision.Bool(1))
        val retries = SearchLeafRetries(session, { 0 }, { true }, { true }, { false },
            { SearchRunEvent.Indeterminate.Cancelled }, SearchRunObserver.None, { error("unexpected replay") },
            maximumLeaves = 1, maximumDecisions = 1)

        assertTrue(retries.retain())
        assertTrue(retries.retain())
        session.popTo(0)
        session.push(SearchDecision.Bool(0))

        assertFalse(retries.retain())
    }

    @Test
    fun `default retention should accept more than 4096 leaves and 65536 decisions`() {
        val session = SearchSession(emptyList())
        session.initialize()
        val retries = SearchLeafRetries(session, { 0 }, { true }, { true }, { false },
            { SearchRunEvent.Indeterminate.Cancelled }, SearchRunObserver.None, { error("unexpected replay") })

        for (mask in 0 until 5_200) {
            session.popTo(0)
            for (bit in 0 until 13) {
                val lit = (bit shl 1) or ((mask ushr bit) and 1)
                session.push(SearchDecision.Bool(lit))
            }
            assertTrue(retries.retain())
        }
        assertTrue(retries.pending)
    }

    @Test
    fun `leaf retention should stop when caller work budget expires`() {
        var spent = 0L
        val control = ExecutionControl({ spent >= 20L }, WorkMeter { spent += it })
        val session = SearchSession(emptyList(), executionControls = SearchExecutionControlAdapter(control))
        session.initialize()
        val retries = SearchLeafRetries(session, { 0 }, { true }, { true }, { false },
            { SearchRunEvent.Indeterminate.Cancelled }, SearchRunObserver.None, { error("unexpected replay") })

        var accepted = 0
        var stopped = false
        for (variable in 0 until 40) {
            session.popTo(0)
            session.push(SearchDecision.Bool(variable shl 1))
            if (retries.retain()) {
                accepted++
            } else {
                stopped = true
                break
            }
        }

        assertTrue(accepted > 0)
        assertTrue(stopped)
        assertTrue(spent >= 20L)
    }

    @Test
    fun `leaf replay should report recorded integer bound decisions instead of internal atoms`() {
        val atoms = SearchAtomRegistry(sourceBooleanCount = 1)
        val session = SearchSession(emptyList(), atoms = atoms)
        session.initialize()
        val original: SearchDecision = SearchDecision.IntAtMost(0, 1)
        session.push(original)
        val attempted = ArrayList<SearchDecision>()
        val committed = ArrayList<SearchDecision>()
        val observer = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                attempted.add(decision)
            }

            override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                committed.add(decision)
            }
        }
        val retries = SearchLeafRetries(
            session, { 0 }, { true },
            committed = { decision ->
                observer.onCommit(decision, session.decisionLevel)
                true
            },
            pause = { false },
            cancelled = { SearchRunEvent.Indeterminate.Cancelled },
            observer = observer,
            openRun = {
                SearchRun(
                    session,
                    SearchSolveParams(),
                    BooleanBranching.None,
                    SearchDecisionBudget.Unlimited,
                    observer,
                    SearchModelContinuation.Chronological,
                    SearchModelPolicy.SurfaceAll,
                    SearchNodePolicy.ExpandAll,
                    SearchRunLifecycle.None,
                    SearchBranchSelection.Default,
                    session.decisionLevel,
                    retryLeaves = false,
                )
            },
        )

        assertTrue(retries.retain())
        session.popTo(0)
        retries.next()

        assertEquals(listOf(original), attempted)
        assertEquals(listOf(original), committed)
    }
}
