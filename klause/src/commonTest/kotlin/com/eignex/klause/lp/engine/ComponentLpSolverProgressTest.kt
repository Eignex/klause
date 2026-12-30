package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class ComponentLpSolverProgressTest {
    @Test
    fun `a completed logical child withholds a point on a strict boundary`() {
        val integer = separateCovers(2, cost = 0L) { addRow(intArrayOf(), longArrayOf(), Relation.LE, 0L) }
        integer.rowStrict[2] = true
        integer.authorityState().componentOwner().use {
            assertTrue(assertNotNull(it.solve()).optimal)

            assertNull(it.exactWitness())
        }
    }

    @Test
    fun `unfinished components require every minimizing bound side`() {
        val builder = LpBuilder()
        builder.addRealVar(0.0, null, cost = -1.0)
        builder.addVar(0L, 5L, cost = 1L)
        builder.addRealRow(intArrayOf(0), doubleArrayOf(1.0), Relation.GE, 1.0)
        builder.addRealRow(intArrayOf(0), doubleArrayOf(1.0), Relation.GE, 2.0)
        builder.addRow(intArrayOf(1), longArrayOf(2L), Relation.GE, 1L)
        builder.build(Sense.MINIMIZE).authorityState().componentOwner().use {
            assertNull(it.resolveBounds(LpFloatAllowance(work = 0L, iterations = 1)))

            val bound = it.exactBound()

            assertNull(bound)
        }
    }

    @Test
    fun `completed children supply one exact aggregate without a full point`() {
        val state = unevenComponents().authorityState()
        state.componentOwner().use {
            val raw = it.resolveBounds(LpFloatAllowance(work = 0L, iterations = 2))
            val bound = assertNotNull(it.exactBound())

            assertNull(raw)
            assertEquals(LpFloatTermination.PIVOTS, it.lastTermination)
            assertEquals(BigFraction.ONE, bound.value)
            assertSame(state, assertNotNull(bound.support).state)
            assertNull(it.exactWitness())
            assertTrue(it.tableauCuts(TableauCutRequest(3, 0)).gomory.isEmpty())
        }
    }

    @Test
    fun `partial component bounds honor certificate refusal`() {
        unevenComponents(blocks = 2).authorityState().componentOwner().use {
            assertNull(it.resolveBounds(LpFloatAllowance(work = 0L, iterations = 1)))

            val bound = it.exactBound(policy = LpCertificationPolicy { _, _ -> false })

            assertNull(bound)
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
        assertNull(owner.exactBound())
        assertFailsWith<IllegalStateException> { owner.resolveBounds() }
        owner.close()
        assertEquals(2, closed)
    }
}
