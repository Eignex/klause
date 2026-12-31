package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AttachedParitiesTest {
    private fun xorSystem(a: Int, b: Int, c: Int, rhs: Int = 0): GaussianXor {
        val seed = AffineXorSeed(
            variables = intArrayOf(a, b, c),
            localCoordinates = intArrayOf(-1, -2, 0),
            rhs = intArrayOf(rhs),
            dependencies = arrayOf(longArrayOf(3L)),
            freeColumns = 2,
        )
        return GaussianXor(listOf(Xor(intArrayOf(Lit.make(a, true), Lit.make(b, true), Lit.make(c, true)), rhs)), seed)
    }

    private fun attachedState(numBoolVars: Int, native: Boolean, vararg parities: GaussianXor): PropagationState {
        val state = PropagationState(Problem(numBoolVars, 0, emptyArray(), emptyArray<Factor>()), Assumptions.None,
            nativeSat = native)
        assertNull(state.runToFixpoint(allFactors = true))
        state.undoLogging = true
        state.setAttachedParities(parities.toList())
        return state
    }

    private fun PropagationState.pinAll(vararg pins: Pair<Int, Boolean>) {
        for ((v, value) in pins) assertTrue(pinBool(v, value))
    }

    private fun forBothLanes(block: (Boolean) -> Unit) {
        block(true)
        block(false)
    }

    @Test
    fun `routed multi system propagation should chain shared variables and ignore unrelated pins`() = forBothLanes {
        val state = attachedState(9, it, xorSystem(1, 2, 3), xorSystem(3, 4, 5, rhs = 1), xorSystem(6, 7, 8))
        state.pinAll(0 to true, 1 to true, 2 to false, 4 to false)
        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(true, state.boolValues[0])
        assertEquals(true, state.boolValues[3])
        assertEquals(false, state.boolValues[5])
        for (v in 6..8) assertNull(state.boolValues[v])
    }

    @Test
    fun `sparse high variable routing should propagate and backtrack shared parity systems`() = forBothLanes {
        val base = 1000
        val state = attachedState(base + 6, it, xorSystem(base, base + 1, base + 2),
            xorSystem(base + 2, base + 3, base + 4))
        val root = state.mark()
        state.pinAll(0 to false, base to true, base + 1 to false, base + 3 to true)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(true, state.boolValues[base + 2])
        assertEquals(false, state.boolValues[base + 4])

        state.undoTo(root)
        state.pinAll(base to false, base + 1 to false, base + 3 to true)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(false, state.boolValues[base + 2])
        assertEquals(true, state.boolValues[base + 4])
    }

    @Test
    fun `backtracking a variable should invalidate only the parity systems containing it`() = forBothLanes {
        val state = attachedState(7, it, xorSystem(1, 2, 3), xorSystem(4, 5, 6))
        state.pinAll(1 to true, 2 to false)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(true, state.boolValues[3])

        val afterFirst = state.mark()
        state.pinAll(0 to true, 4 to true, 5 to false)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(true, state.boolValues[6])

        state.undoTo(afterFirst)
        assertEquals(true, state.boolValues[3])
        assertNull(state.boolValues[0])
        assertNull(state.boolValues[6])

        state.pinAll(4 to false, 5 to false)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(true, state.boolValues[3])
        assertEquals(false, state.boolValues[6])
    }

    @Test
    fun `retracting a shared variable should restore sibling parity across every system containing it`() =
        forBothLanes {
            val state = attachedState(5, it, xorSystem(0, 1, 2), xorSystem(0, 3, 4, rhs = 1))
            state.pinAll(1 to false, 3 to false)
            assertNull(state.runToFixpoint(allFactors = false))

            val mark = state.mark()
            state.pinAll(0 to true)
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[2])
            assertEquals(false, state.boolValues[4])

            state.undoTo(mark)
            state.pinAll(0 to false)
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(false, state.boolValues[2])
            assertEquals(true, state.boolValues[4])
        }

    @Test
    fun `dynamic attachment should replace and detach parity systems cleanly`() = forBothLanes {
        val state = attachedState(8, it)
        assertNull(state.attachedParities)
        val root = state.mark()

        state.pinAll(0 to true, 1 to false)
        state.setAttachedParities(listOf(xorSystem(0, 1, 2), xorSystem(2, 3, 4)))
        assertEquals(2, state.attachedParities?.size)
        state.pinAll(3 to true)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(true, state.boolValues[2])
        assertEquals(false, state.boolValues[4])

        state.setAttachedParities(listOf(xorSystem(5, 6, 7, rhs = 1)))
        assertEquals(1, state.attachedParities?.size)
        state.pinAll(5 to false, 6 to false)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(true, state.boolValues[7])

        state.setAttachedParities(emptyList())
        assertNull(state.attachedParities)
        state.undoTo(root)
        assertNull(state.boolValues[0])
        assertNull(state.boolValues[7])
    }

    @Test
    fun `multi system conflict should report minimal assigned support and recover after undo`() = forBothLanes {
        val state = attachedState(6, it, xorSystem(0, 1, 2), xorSystem(3, 4, 5, rhs = 1))
        state.pinAll(0 to false, 1 to false)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(false, state.boolValues[2])

        val mid = state.mark()
        state.pinAll(3 to false, 4 to false, 5 to false)
        assertNotNull(state.runToFixpoint(allFactors = false))
        assertContentEquals(intArrayOf(Lit.make(3, true), Lit.make(4, true), Lit.make(5, true)),
            state.nativeConflictReason)

        state.undoTo(mid)
        state.pinAll(3 to false, 4 to false)
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(false, state.boolValues[2])
        assertEquals(true, state.boolValues[5])
    }

    @Test
    fun `interrupted multi system routing should resume to complete deductions`() {
        for (stopAfter in listOf(1, 3, 6, 12, 24, 48)) {
            val state = attachedState(8, true, xorSystem(0, 1, 2), xorSystem(2, 3, 4), xorSystem(5, 6, 7, rhs = 1))
            state.pinAll(0 to true, 1 to false, 3 to true, 5 to false, 6 to false)
            state.workLimit = state.work + stopAfter - 1

            assertNull(state.runToFixpoint(allFactors = false))
            assertTrue(state.runCancelled)
            state.workLimit = Long.MAX_VALUE
            state.runCancelled = false

            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[2])
            assertEquals(false, state.boolValues[4])
            assertEquals(true, state.boolValues[7])
        }
    }
}
