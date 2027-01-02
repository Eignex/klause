package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class SearchComponentSetTest {
    @Test
    fun `a session should check the components it initialized even if the caller reuses the list`() {
        val components = mutableListOf<SearchComponent>(object : SearchComponent {
            override fun check(context: SearchContext) = ComponentCheck.Infeasible()
        })
        val session = SearchSession(components)
        session.initialize()

        components.clear()

        assertIs<SearchResult.Exhausted>(session.solve(0))
    }

    @Test
    fun `a caller should not be able to withdraw an installed brancher`() {
        for (throughSet in listOf(false, true)) {
            val branches = listOf(SearchDecision.Bool(0), SearchDecision.Bool(1))
            val branchers = mutableListOf<SearchBrancher>(object : SearchBrancher {
                override fun nextBranch(context: SearchContext) = branches
            })
            val session = if (throughSet) {
                val set = SearchComponentSet(emptyList(), branchers)
                branchers.clear()
                set.session()
            } else {
                SearchSession(emptyList(), branchers = branchers).also { branchers.clear() }
            }

            assertEquals(branches, session.branchAlternatives())
        }
    }

    @Test
    fun `both session overloads should share one mutable component claim`() {
        for (explicitControls in listOf(false, true)) {
            var initializations = 0
            val component = object : SearchComponent {
                override fun initialize(context: SearchContext): ComponentResult {
                    initializations++
                    return ComponentResult.Consistent
                }
            }
            val components = SearchComponentSet(listOf(component))
            val session = if (explicitControls) {
                components.session(executionControls = SearchExecutionControlAdapter(ExecutionControl.Never))
            } else {
                components.session()
            }
            assertIs<ComponentResult.Consistent>(session.initialize())

            assertFailsWith<IllegalStateException> { components.session() }
            assertFailsWith<IllegalStateException> {
                components.session(executionControls = SearchExecutionControlAdapter(ExecutionControl.Never))
            }

            assertEquals(1, initializations)
        }
    }
}
