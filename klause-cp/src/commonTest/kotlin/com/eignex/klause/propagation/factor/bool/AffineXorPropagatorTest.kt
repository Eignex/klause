package com.eignex.klause.propagation.factor.bool

import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AffineXorPropagatorTest {
    private fun attachedState(numBoolVars: Int, rows: List<Xor>, seed: AffineXorSeed): PropagationState =
        rootPropagatedState(Problem(numBoolVars, 0, emptyArray(), emptyArray<Factor>())).also {
            it.setAttachedParities(listOf(GaussianXor(rows, seed)))
        }

    @Test
    fun `affine deductions should combine assignments across propagation rounds`() {
        for (phase in listOf(false, true)) {
            val seed = AffineXorSeed(intArrayOf(-1, -2, -3, 0, 1, 2), intArrayOf(0, 0, 0),
                arrayOf(longArrayOf(3L), longArrayOf(6L), longArrayOf(5L)), 3)
            val rows = listOf(Xor(intArrayOf(0, 2, 6), 0), Xor(intArrayOf(2, 4, 8), 0),
                Xor(intArrayOf(0, 4, 10), 0))
            val state = attachedState(6, rows, seed)
            assertTrue(state.pinBool(3, phase))
            assertNull(state.runToFixpoint(allFactors = false))
            assertNull(state.boolValues[5])

            assertTrue(state.pinBool(4, true))
            assertNull(state.runToFixpoint(allFactors = false))

            assertEquals(!phase, state.boolValues[5])
            for (variable in 0 until 3) assertNull(state.boolValues[variable])
        }
    }

    @Test
    fun `affine pins should explain wide assigned support without truncation`() {
        for (width in listOf(64, 65)) {
            val coordinates = IntArray(width + 1) { if (it < width) -it - 1 else 0 }
            val dependencies = LongArray((width + 63) / 64) { if (it == 0) -1L else 1L }
            val seed = AffineXorSeed(coordinates, intArrayOf(0), arrayOf(dependencies), width)
            val rows = listOf(Xor(IntArray(width + 1) { Lit.make(it, true) }, 0))
            val state = attachedState(width + 1, rows, seed)
            for (variable in 0 until width) assertTrue(state.pinBool(variable, false))

            assertNull(state.runToFixpoint(allFactors = false))

            assertEquals(false, state.boolValues[width])
            assertEquals(width, state.booleanReasons.antecedentsAt(width)?.size)
        }
    }

    @Test
    fun `inconsistent affine assignments should retain their assigned support`() {
        for (phase in 0..1) {
            val seed = AffineXorSeed(intArrayOf(-1, -2, 0), intArrayOf(phase), arrayOf(longArrayOf(3L)), 2)
            val state = attachedState(3, listOf(Xor(intArrayOf(0, 2, 4), phase)), seed)
            assertTrue(state.pinBool(0, false))
            assertTrue(state.pinBool(1, false))
            assertTrue(state.pinBool(2, phase == 0))

            assertNotNull(state.runToFixpoint(allFactors = false))

            assertContentEquals(intArrayOf(0, 2, Lit.make(2, phase != 0)), state.nativeConflictReason)
        }
    }

    @Test
    fun `restored affine assignments should determine the sibling parity`() {
        val seed = AffineXorSeed(intArrayOf(-1, -2, 0), intArrayOf(0), arrayOf(longArrayOf(3L)), 2)
        val state = attachedState(3, listOf(Xor(intArrayOf(0, 2, 4), 0)), seed)
        val root = state.mark()
        assertTrue(state.pinBool(0, true))
        assertTrue(state.pinBool(2, false))
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(true, state.boolValues[1])

        state.undoTo(root)
        assertTrue(state.pinBool(0, false))
        assertTrue(state.pinBool(2, false))
        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(false, state.boolValues[1])
    }

    @Test
    fun `interrupted affine elimination should restart from current assignments`() {
        for (stopAfter in listOf(1, 4, 8, 16, 24, 32)) {
            val seed = AffineXorSeed(intArrayOf(-1, -2, 0), intArrayOf(0), arrayOf(longArrayOf(3L)), 2)
            val state = attachedState(3, listOf(Xor(intArrayOf(0, 2, 4), 0)), seed)
            assertTrue(state.pinBool(0, false))
            assertTrue(state.pinBool(2, true))
            state.workLimit = state.work + stopAfter - 1

            assertNull(state.runToFixpoint(allFactors = false))
            assertTrue(state.runCancelled)
            assertTrue(state.boolValues[1] == null || state.boolValues[1] == true)
            state.workLimit = Long.MAX_VALUE
            state.runCancelled = false

            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(true, state.boolValues[1])
        }
    }
}
