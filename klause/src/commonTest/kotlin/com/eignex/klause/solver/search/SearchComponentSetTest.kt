package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class SearchComponentSetTest {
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
