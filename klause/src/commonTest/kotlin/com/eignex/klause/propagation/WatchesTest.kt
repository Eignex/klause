package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals

class WatchesTest {
    @Test
    fun `moving watches off a shared bound literal should keep every other watch with its blocker`() {
        val state = freshState()
        val shared = Lit.make(state.atomVarLe(0, 5), true)
        val elsewhere = Lit.make(state.atomVarGe(0, 2), true)
        for (factor in 10 until 50) state.installLitWatch(shared, factor, Lit.make(factor, true))
        val slot = state.atomLitWatchIndex(shared)

        for (factor in 10 until 50 step 3) state.refreshAtomBlocker(factor, shared, Lit.make(factor, true))
        for (factor in 10 until 50 step 2) state.moveBoolWatcher(factor, shared, elsewhere)

        val watchers = checkNotNull(state.atoms.watchersByLit[slot]).toIntArray()
        val blockers = checkNotNull(state.atoms.blockersByLit[slot]).toIntArray()
        assertEquals((11 until 50 step 2).toSet(), watchers.toSet())
        assertEquals(watchers.map { Lit.make(it, true) }, blockers.toList())
    }

    @Test
    fun `a watch reordered behind its recorded position should still take its blocker`() {
        val state = freshState()
        val shared = Lit.make(state.atomVarLe(0, 5), true)
        for (factor in 10 until 50) state.installLitWatch(shared, factor, NO_BLOCKER)
        val slot = state.atomLitWatchIndex(shared)
        state.refreshAtomBlocker(10, shared, NO_BLOCKER)
        val watchers = checkNotNull(state.atoms.watchersByLit[slot])
        watchers[0] = 11
        watchers[1] = 10

        state.refreshAtomBlocker(10, shared, Lit.make(3, true))

        val blockers = checkNotNull(state.atoms.blockersByLit[slot])
        assertEquals(listOf(NO_BLOCKER, Lit.make(3, true)), listOf(blockers[0], blockers[1]))
    }

    private fun freshState(): PropagationState = PropagationState(
        Problem(numBoolVars = 64, numIntVars = 1, intDomains = arrayOf(IntDomain(0, 10)), factors = arrayOf<Factor>()),
        Assumptions.None,
    ).also { it.undoLogging = true }
}
