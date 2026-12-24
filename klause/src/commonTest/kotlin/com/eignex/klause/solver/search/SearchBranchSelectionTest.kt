package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertSame

class SearchBranchSelectionTest {
    @Test
    fun `default selection should not consult components when Boolean alternatives exist`() {
        val alternatives = listOf(SearchDecision.Bool(0), SearchDecision.Bool(1))
        val sources = object : SearchBranchSources {
            override fun booleanAlternatives(): List<SearchDecision> = alternatives
            override fun componentAlternatives(kind: SearchBranchKind?): List<SearchDecision>? =
                error("component proposal was evaluated")
        }

        val selected = SearchBranchSelection.Default.alternatives(sources)

        assertSame(alternatives, selected)
    }

    @Test
    fun `explicit priority should select the first available category lazily`() {
        for (first in SearchBranchKind.entries) {
            val consulted = ArrayList<SearchBranchKind>()
            val alternatives = listOf(SearchDecision.IntEqual(0, 0), SearchDecision.IntEqual(0, 1))
            val sources = object : SearchBranchSources {
                override fun booleanAlternatives(): List<SearchDecision>? {
                    consulted += SearchBranchKind.Boolean
                    return alternatives
                }
                override fun componentAlternatives(kind: SearchBranchKind?): List<SearchDecision>? {
                    consulted += requireNotNull(kind)
                    return alternatives
                }
            }
            val order = listOf(first) + SearchBranchKind.entries.filter { it != first }

            val selected = SearchBranchSelection.Priority(order).alternatives(sources)

            assertSame(alternatives, selected)
            assertEquals(listOf(first), consulted)
        }
    }

    @Test
    fun `priority should fall through unavailable categories without dropping alternatives`() {
        val consulted = ArrayList<SearchBranchKind>()
        val alternatives = listOf(SearchDecision.IntEqual(0, 0), SearchDecision.IntEqual(0, 1))
        val sources = object : SearchBranchSources {
            override fun booleanAlternatives(): List<SearchDecision>? = null
            override fun componentAlternatives(kind: SearchBranchKind?): List<SearchDecision>? {
                consulted += requireNotNull(kind)
                return if (kind == SearchBranchKind.Arithmetic) alternatives else null
            }
        }

        val selected = SearchBranchSelection.Priority(
            listOf(
                SearchBranchKind.Finite,
                SearchBranchKind.Boolean,
                SearchBranchKind.Arithmetic,
            ),
        ).alternatives(sources)

        assertSame(alternatives, selected)
        assertEquals(listOf(SearchBranchKind.Finite, SearchBranchKind.Boolean, SearchBranchKind.Arithmetic), consulted)
    }

    @Test
    fun `priority should snapshot the supplied order`() {
        val order = mutableListOf(SearchBranchKind.Arithmetic, SearchBranchKind.Finite, SearchBranchKind.Boolean)
        val policy = SearchBranchSelection.Priority(order)
        val consulted = ArrayList<SearchBranchKind>()
        val sources = object : SearchBranchSources {
            override fun booleanAlternatives(): List<SearchDecision>? = error("Boolean proposal was evaluated")
            override fun componentAlternatives(kind: SearchBranchKind?): List<SearchDecision> {
                consulted += requireNotNull(kind)
                return emptyList()
            }
        }
        order.reverse()

        policy.alternatives(sources)

        assertEquals(listOf(SearchBranchKind.Arithmetic), consulted)
    }

    @Test
    fun `default selection should preserve Boolean installed legacy and independent proposal order`() {
        val commits = ArrayList<Int>()
        val installed = object : SearchBrancher, SearchBranchProposal {
            override val branchKind = SearchBranchKind.Arithmetic
            override fun nextBranch(context: SearchContext): List<SearchDecision>? = splitOn(1, context)
            override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
        }
        val legacy = branchWith { splitOn(2, it) }
        val independent = proposal(SearchBranchKind.Finite) { splitOn(3, it) }
        val session = SearchComponentSet(listOf(installed), listOf(legacy), listOf(independent)).session()
        session.initialize()
        val run = session.openRun(1, observer = recordVariables(commits))

        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(listOf(0, 1, 2, 3), commits)
    }

    @Test
    fun `category priority should change selection without changing deductive installation order`() {
        for (first in SearchBranchKind.entries) {
            val initialized = ArrayList<Int>()
            val commits = ArrayList<Int>()
            val components = listOf(SearchBranchKind.Finite, SearchBranchKind.Arithmetic).mapIndexed { index, kind ->
                object : SearchBrancher, SearchBranchProposal {
                    override val branchKind = kind
                    override fun initialize(context: SearchContext): ComponentResult {
                        initialized += index + 1
                        return ComponentResult.Consistent
                    }
                    override fun nextBranch(context: SearchContext): List<SearchDecision>? = splitOn(index + 1, context)
                    override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible
                }
            }
            val session = SearchSession(components)
            session.initialize()
            val order = listOf(first) + SearchBranchKind.entries.filter { it != first }
            val run = session.openRun(1, branchSelection = SearchBranchSelection.Priority(order),
                observer = recordVariables(commits))

            assertIs<SearchRunEvent.Satisfied>(run.next())

            assertEquals(listOf(1, 2), initialized)
            assertEquals(order.map { it.ordinal }, commits)
        }
    }

    @Test
    fun `independent proposals should traverse every alternative through an installed checker`() {
        for (selection in listOf(
            SearchBranchSelection.Default,
            SearchBranchSelection.Priority(
                listOf(SearchBranchKind.Arithmetic, SearchBranchKind.Finite, SearchBranchKind.Boolean),
            ),
        )) {
            val checked = ArrayList<Boolean?>()
            val component = leafCheck { context ->
                checked += context.boolValue(0)
                ComponentCheck.Feasible
            }
            val proposal = proposal(SearchBranchKind.Arithmetic) { splitOn(0, it) }
            val session = SearchComponentSet(listOf(component), proposals = listOf(proposal)).session()
            session.initialize()
            val run = session.openRun(0, branchSelection = selection)

            assertIs<SearchRunEvent.Satisfied>(run.next())
            assertIs<SearchRunEvent.Satisfied>(run.next())
            assertEquals(SearchRunEvent.Exhausted, run.next())

            assertEquals(listOf<Boolean?>(true, false), checked)
        }
    }

    @Test
    fun `an unknown selected leaf should prevent exhaustion from becoming a refutation`() {
        val component = leafCheck { context ->
            if (context.boolValue(0) == true) ComponentCheck.Indeterminate else ComponentCheck.Infeasible()
        }
        val proposal = proposal(SearchBranchKind.Arithmetic) { splitOn(0, it) }
        val session = SearchSession(listOf(component), proposals = listOf(proposal))
        session.initialize()
        val run = session.openRun(
            0,
            branchSelection = SearchBranchSelection.Priority(
                listOf(SearchBranchKind.Arithmetic, SearchBranchKind.Boolean, SearchBranchKind.Finite),
            ),
        )

        assertEquals(SearchRunEvent.Indeterminate.Component, run.next())
    }

    @Test
    fun `an empty independent proposal should exhaust without checking a leaf`() {
        val component = leafCheck { error("leaf was checked") }
        val proposal = proposal(SearchBranchKind.Arithmetic) { emptyList() }
        val session = SearchSession(listOf(component), proposals = listOf(proposal))
        session.initialize()
        val run = session.openRun(
            0,
            branchSelection = SearchBranchSelection.Priority(
                listOf(SearchBranchKind.Arithmetic, SearchBranchKind.Finite, SearchBranchKind.Boolean),
            ),
        )

        assertEquals(SearchRunEvent.Exhausted, run.next())
    }

    @Test
    fun `cancellation should prevent consulting independent proposals`() {
        val proposal = proposal(SearchBranchKind.Finite) { error("proposal was consulted") }
        val session = SearchSession(emptyList(), cancellation = ExecutionControl { true }, proposals = listOf(proposal))
        val run = session.openRun(
            0,
            branchSelection = SearchBranchSelection.Priority(
                listOf(SearchBranchKind.Finite, SearchBranchKind.Arithmetic, SearchBranchKind.Boolean),
            ),
        )

        assertIs<SearchRunEvent.Indeterminate>(run.next())
    }

    private fun proposal(kind: SearchBranchKind, next: (SearchContext) -> List<SearchDecision>?) =
        object : SearchBranchProposal {
            override val branchKind = kind
            override fun nextBranch(context: SearchContext): List<SearchDecision>? = next(context)
        }

    private fun splitOn(variable: Int, context: SearchContext): List<SearchDecision>? =
        if (context.boolValue(variable) != null) null
        else listOf(SearchDecision.Bool(variable * 2), SearchDecision.Bool(variable * 2 + 1))

    private fun recordVariables(variables: MutableList<Int>) = object : SearchRunObserver {
        override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
            variables += (decision as SearchDecision.Bool).literal ushr 1
        }
    }
}
