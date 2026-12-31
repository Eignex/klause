package com.eignex.klause.localsearch.factor.global.internals

import com.eignex.klause.factor.global.GLOBAL_MOVE_ATTEMPT_STRIDE
import com.eignex.klause.factor.global.GLOBAL_STRUCTURED_MOVE_CAP
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.OptionalPresence.isPresentInAssignment
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.solution.Move
import com.eignex.util.arrays.emptyIntArray

// Swaps two variables' values when each lies in the other's root domain.
internal fun proposeRandomSwaps(
    state: LocalSearchState,
    vars: IntArray,
    sink: MoveSink,
    presents: IntArray = emptyIntArray(),
) {
    if (vars.size < 2) return
    attemptMoves(GLOBAL_STRUCTURED_MOVE_CAP, GLOBAL_MOVE_ATTEMPT_STRIDE) {
        val ai = state.rng.nextInt(vars.size)
        val bi = state.rng.nextInt(vars.size)
        val a = vars[ai]
        val b = vars[bi]
        if (a == b) return@attemptMoves false
        if (!isPresentInAssignment(presents, ai, state)) return@attemptMoves false
        if (!isPresentInAssignment(presents, bi, state)) return@attemptMoves false
        val va = state.assignment.intValue(a)
        val vb = state.assignment.intValue(b)
        if (va == vb) return@attemptMoves false
        if (vb !in state.rootDomains[a] || va !in state.rootDomains[b]) return@attemptMoves false
        sink.addCompound(listOf(Move.IntSet(a, vb), Move.IntSet(b, va)))
        true
    }
}
