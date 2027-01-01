package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ComponentLpSolverProgressTest {
    @Test
    fun `a pivot stop should withhold the result and its tableaux`() {
        unevenComponents().authorityState().componentOwner().use {
            val raw = it.resolveBounds(LpFloatAllowance(work = 0L, iterations = 2))

            assertNull(raw)
            assertEquals(LpFloatTermination.PIVOTS, it.lastTermination)
            assertTrue(it.tableauCuts(TableauCutRequest(3, 0)).gomory.isEmpty())
        }
    }

    @Test
    fun `partial component adoption should retire every child and clear old proof evidence`() {
        val trail = LpBoundTrail(assertNotNull(separateCovers(2).authoritativeModel()))
        var acquired = 0
        var closed = 0
        val factory = persistentEngineFactory { request ->
            val decline = acquired++ == 1
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override fun adopt(state: LpExactState, token: ExecutionControl): Boolean =
                    !decline && delegate.adopt(state, token)
                override fun close() {
                    closed++
                    delegate.close()
                }
            }
        }
        val owner = trail.state.componentOwner(factory)
        assertNotNull(owner.solve())
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(3L)), 7L))
        assertTrue(trail.assertBound(1, false, ExactLpSide(ExactLpNumber.of(3L)), 8L))

        assertFalse(owner.adopt(trail.state))

        assertEquals(2, closed)
        assertNull(owner.solvedExactState)
        assertFailsWith<IllegalStateException> { owner.resolveBounds() }
        owner.close()
        assertEquals(2, closed)
    }
}
