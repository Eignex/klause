package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals

class WatchesTest {
    @Test
    fun `moving watches off a shared bound literal should keep every other watch with its blocker`() {
        val state = freshState()
        val shared = Lit.make(state.atomVarLe(0, 5), true)
        val elsewhere = Lit.make(state.atomVarGe(0, 2), true)
        for (factor in 10..12) state.installLitWatch(shared, factor, Lit.make(factor, true))

        state.moveBoolWatcher(10, shared, elsewhere)
        state.moveBoolWatcher(11, shared, elsewhere)

        val slot = state.atomLitWatchIndex(shared)
        assertEquals(listOf(12), state.atoms.watchersByLit[slot]?.toIntArray()?.toList())
        assertEquals(listOf(Lit.make(12, true)), state.atoms.blockersByLit[slot]?.toIntArray()?.toList())
    }

    @Test
    fun `a watch reordered behind its recorded position should still take its blocker`() {
        val state = freshState()
        val shared = Lit.make(state.atomVarLe(0, 5), true)
        state.installLitWatch(shared, 10, NO_BLOCKER)
        state.installLitWatch(shared, 11, NO_BLOCKER)
        val slot = state.atomLitWatchIndex(shared)
        val watchers = checkNotNull(state.atoms.watchersByLit[slot])
        watchers[0] = 11
        watchers[1] = 10

        state.refreshAtomBlocker(11, shared, Lit.make(3, true))

        assertEquals(listOf(Lit.make(3, true), NO_BLOCKER), state.atoms.blockersByLit[slot]?.toIntArray()?.toList())
    }

    private fun freshState(): PropagationState = PropagationState(
        Problem(numBoolVars = 16, numIntVars = 1, intDomains = arrayOf(IntDomain(0, 10)), factors = arrayOf<Factor>()),
        Assumptions.None,
    ).also { it.undoLogging = true }
}
