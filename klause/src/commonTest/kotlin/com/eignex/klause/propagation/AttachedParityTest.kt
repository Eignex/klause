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

class AttachedParityTest {
    private fun xorSystem(a: Int, b: Int, c: Int, rhs: Int = 0): GaussianXor {
        val seed = AffineXorSeed(
            variables = intArrayOf(a, b, c),
            localCoordinates = intArrayOf(-1, -2, 0),
            rhs = intArrayOf(rhs),
            dependencies = arrayOf(longArrayOf(3L)),
            freeColumns = 2,
        )
        val row = Xor(intArrayOf(Lit.make(a, true), Lit.make(b, true), Lit.make(c, true)), rhs)
        return GaussianXor(listOf(row), seed)
    }

    private fun attachedState(numBoolVars: Int, native: Boolean, vararg parities: GaussianXor): PropagationState {
        val problem = Problem(numBoolVars, 0, emptyArray(), emptyArray<Factor>())
        val state = PropagationState(problem, Assumptions.None, nativeSat = native)
        assertNull(state.runToFixpoint(allFactors = true))
        state.undoLogging = true
        state.setAttachedParities(parities.toList())
        return state
    }

    @Test
    fun `routed multi system propagation should chain shared variables and ignore unrelated pins`() {
        for (native in listOf(true, false)) {
            val state = attachedState(
                numBoolVars = 9,
                native = native,
                xorSystem(1, 2, 3, rhs = 0),
                xorSystem(3, 4, 5, rhs = 1),
                xorSystem(6, 7, 8, rhs = 0),
            )
            assertTrue(state.pinBool(0, true))
            assertTrue(state.pinBool(1, true))
            assertTrue(state.pinBool(2, false))
            assertTrue(state.pinBool(4, false))

            assertNull(state.runToFixpoint(allFactors = false))

            assertEquals(true, state.boolValues[0])
            assertEquals(true, state.boolValues[3])
            assertEquals(false, state.boolValues[5])
            assertNull(state.boolValues[6])
            assertNull(state.boolValues[7])
            assertNull(state.boolValues[8])
        }
    }

    @Test
    fun `sparse high variable routing should propagate and backtrack shared parity systems`() {
        for (native in listOf(true, false)) {
            val base = 1000
            val state = attachedState(
                numBoolVars = base + 6,
                native = native,
                xorSystem(base, base + 1, base + 2, rhs = 0),
                xorSystem(base + 2, base + 3, base + 4, rhs = 0),
            )
            val root = state.mark()
            assertTrue(state.pinBool(0, false))
            assertTrue(state.pinBool(base, true))
            assertTrue(state.pinBool(base + 1, false))
            assertTrue(state.pinBool(base + 3, true))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[base + 2])
            assertEquals(false, state.boolValues[base + 4])

            state.undoTo(root)
            assertTrue(state.pinBool(base, false))
            assertTrue(state.pinBool(base + 1, false))
            assertTrue(state.pinBool(base + 3, true))
            assertNull(state.runToFixpoint(allFactors = false))

            assertEquals(false, state.boolValues[base + 2])
            assertEquals(true, state.boolValues[base + 4])
        }
    }

    @Test
    fun `backtracking a variable should invalidate only the parity systems containing it`() {
        for (native in listOf(true, false)) {
            val state = attachedState(
                numBoolVars = 7,
                native = native,
                xorSystem(1, 2, 3, rhs = 0),
                xorSystem(4, 5, 6, rhs = 0),
            )
            assertTrue(state.pinBool(1, true))
            assertTrue(state.pinBool(2, false))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[3])

            val afterFirst = state.mark()
            assertTrue(state.pinBool(0, true))
            assertTrue(state.pinBool(4, true))
            assertTrue(state.pinBool(5, false))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[6])

            state.undoTo(afterFirst)
            assertEquals(true, state.boolValues[3])
            assertNull(state.boolValues[0])
            assertNull(state.boolValues[6])

            assertTrue(state.pinBool(4, false))
            assertTrue(state.pinBool(5, false))
            assertNull(state.runToFixpoint(allFactors = false))

            assertEquals(true, state.boolValues[3])
            assertEquals(false, state.boolValues[6])
        }
    }

    @Test
    fun `retracting a shared variable should restore sibling parity across every system containing it`() {
        for (native in listOf(true, false)) {
            val state = attachedState(
                numBoolVars = 5,
                native = native,
                xorSystem(0, 1, 2, rhs = 0),
                xorSystem(0, 3, 4, rhs = 1),
            )
            assertTrue(state.pinBool(1, false))
            assertTrue(state.pinBool(3, false))
            assertNull(state.runToFixpoint(allFactors = false))

            val mark = state.mark()
            assertTrue(state.pinBool(0, true))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[2])
            assertEquals(false, state.boolValues[4])

            state.undoTo(mark)
            assertTrue(state.pinBool(0, false))
            assertNull(state.runToFixpoint(allFactors = false))

            assertEquals(false, state.boolValues[2])
            assertEquals(true, state.boolValues[4])
        }
    }

    @Test
    fun `dynamic attachment should replace and detach parity systems cleanly`() {
        for (native in listOf(true, false)) {
            val state = attachedState(numBoolVars = 8, native = native)
            assertNull(state.attachedParities)
            val root = state.mark()

            assertTrue(state.pinBool(0, true))
            assertTrue(state.pinBool(1, false))
            state.setAttachedParities(listOf(xorSystem(0, 1, 2, rhs = 0), xorSystem(2, 3, 4, rhs = 0)))
            assertEquals(2, state.attachedParities?.size)
            assertTrue(state.pinBool(3, true))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[2])
            assertEquals(false, state.boolValues[4])

            state.setAttachedParities(listOf(xorSystem(5, 6, 7, rhs = 1)))
            assertEquals(1, state.attachedParities?.size)
            assertTrue(state.pinBool(5, false))
            assertTrue(state.pinBool(6, false))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[7])

            state.setAttachedParities(emptyList())
            assertNull(state.attachedParities)
            state.undoTo(root)
            assertNull(state.boolValues[0])
            assertNull(state.boolValues[7])
        }
    }

    @Test
    fun `multi system conflict should report minimal assigned support and recover after undo`() {
        for (native in listOf(true, false)) {
            val state = attachedState(
                numBoolVars = 6,
                native = native,
                xorSystem(0, 1, 2, rhs = 0),
                xorSystem(3, 4, 5, rhs = 1),
            )
            assertTrue(state.pinBool(0, false))
            assertTrue(state.pinBool(1, false))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(false, state.boolValues[2])

            val mid = state.mark()
            assertTrue(state.pinBool(3, false))
            assertTrue(state.pinBool(4, false))
            assertTrue(state.pinBool(5, false))

            assertNotNull(state.runToFixpoint(allFactors = false))
            assertContentEquals(
                intArrayOf(Lit.make(3, true), Lit.make(4, true), Lit.make(5, true)),
                state.nativeConflictReason,
            )

            state.undoTo(mid)
            assertTrue(state.pinBool(3, false))
            assertTrue(state.pinBool(4, false))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(false, state.boolValues[2])
            assertEquals(true, state.boolValues[5])
        }
    }

    @Test
    fun `interrupted multi system routing should resume to complete deductions`() {
        for (stopAfter in listOf(1, 3, 6, 12, 24, 48)) {
            val state = attachedState(
                numBoolVars = 8,
                native = true,
                xorSystem(0, 1, 2, rhs = 0),
                xorSystem(2, 3, 4, rhs = 0),
                xorSystem(5, 6, 7, rhs = 1),
            )
            assertTrue(state.pinBool(0, true))
            assertTrue(state.pinBool(1, false))
            assertTrue(state.pinBool(3, true))
            assertTrue(state.pinBool(5, false))
            assertTrue(state.pinBool(6, false))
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
