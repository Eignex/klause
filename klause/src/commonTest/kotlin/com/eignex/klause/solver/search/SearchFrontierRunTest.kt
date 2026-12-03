package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SearchFrontierRunTest {
    @Test
    fun `a frontier decision should report no commit when the charge fails`() {
        val session = SearchSession(emptyList())
        session.initialize()
        var commits = 0
        val policy = object : SearchNodePolicy {
            override fun beforeBranch(context: SearchContext): SearchNodeDisposition = SearchNodeDisposition.Expand
        }
        val run = SearchFrontierRun(session, SearchSolveParams(), BooleanBranching.SourceOrder(1), policy,
            SearchDecisionBudget { false }, { 0 }, Comparator<Int> { left, right -> left.compareTo(right) }, { false },
            prepareDecisionCommit = { { commits++ } })

        assertIs<SearchRunEvent.Indeterminate.Budget>(run.next())
        assertEquals(0, commits)
    }

    @Test
    fun `frontier should carry the selected parent rank to only the preferred child`() {
        assertEquals(listOf("0-", "00", "1-", "10", "11", "01"), preferredVisits(firstRank = 10))
    }

    private fun preferredVisits(firstRank: Int): List<String> {
        val session = SearchSession(emptyList())
        val visited = ArrayList<String>()
        session.initialize()
        val policy = object : SearchNodePolicy {
            override fun beforeBranch(context: SearchContext): SearchNodeDisposition {
                val left = context.boolValue(0) ?: return SearchNodeDisposition.Expand
                val right = context.boolValue(1)
                val leftLabel = if (left) "1" else "0"
                visited += leftLabel + when (right) {
                    true -> "1"
                    false -> "0"
                    null -> "-"
                }
                return if (right == null) SearchNodeDisposition.Expand else SearchNodeDisposition.Prune
            }
        }
        val run = SearchFrontierRun(session, SearchSolveParams(), BooleanBranching.SourceOrder(2), policy,
            SearchDecisionBudget.Unlimited, { if (session.boolValue(0) == false) firstRank else 0 },
            Comparator<Int> { left, right -> left.compareTo(right) },
            { false }, preferFirstChild = { session.boolValue(0) == false && session.boolValue(1) == null })

        assertIs<SearchRunEvent.Exhausted>(run.next())
        return visited
    }

    @Test
    fun `frontier should resume in bound order without dropping siblings`() {
        val session = SearchSession(emptyList())
        val visited = ArrayList<String>()
        var released = false
        session.initialize()
        val policy = object : SearchNodePolicy {
            override fun beforeBranch(context: SearchContext): SearchNodeDisposition {
                val left = context.boolValue(0) ?: return SearchNodeDisposition.Expand
                val right = context.boolValue(1) ?: return SearchNodeDisposition.Expand
                visited += "${if (left) 1 else 0}${if (right) 1 else 0}"
                return SearchNodeDisposition.Prune
            }
        }
        val run = SearchFrontierRun(session, SearchSolveParams(), BooleanBranching.SourceOrder(2), policy,
            SearchDecisionBudget.Unlimited, {
                when (session.boolValue(0)) {
                    false -> 10
                    true -> 1
                    null -> 0
                }
            }, Comparator<Int> { left, right -> left.compareTo(right) }, { visited.size == 1 && !released })

        assertIs<SearchRunEvent.Paused>(run.next())
        released = true
        val result = run.next()

        assertIs<SearchRunEvent.Exhausted>(result)
        assertEquals(listOf("10", "11", "00", "01"), visited)
    }
}
