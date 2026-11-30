package com.eignex.klause.solver.search

import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SearchFrontierRunTest {
    @Test
    fun `a surviving child can inherit its parents bound rank`() {
        assertEquals(listOf("01", "10", "11", "00"), visitOrder(FrontierPriorityInheritance.Rank, penalizeLeft = true))
    }

    @Test
    fun `a surviving child can inherit its parents order at the same rank`() {
        assertEquals(listOf("01", "00", "10", "11"), visitOrder(FrontierPriorityInheritance.Fifo, penalizeLeft = false))
    }

    private fun visitOrder(inheritance: FrontierPriorityInheritance, penalizeLeft: Boolean): List<String> {
        val session = SearchSession(emptyList())
        val visited = ArrayList<String>()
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
            SearchDecisionBudget.Unlimited, { if (penalizeLeft && session.boolValue(0) == false) 10 else 0 },
            Comparator<Int> { left, right -> left.compareTo(right) }, { false },
            inheritPriority = {
                if (session.boolValue(0) == false && it == SearchDecision.Bool(Lit.make(1, true))) inheritance
                else null
            })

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
