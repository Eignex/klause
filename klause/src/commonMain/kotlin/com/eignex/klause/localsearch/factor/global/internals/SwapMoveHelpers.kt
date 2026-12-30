package com.eignex.klause.localsearch.factor.global.internals

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.solution.Move

// Swaps two variables' values when each lies in the other's root domain.
internal inline fun proposeRandomSwaps(
    state: LocalSearchState,
    vars: IntArray,
    sink: MoveSink,
    cap: Int,
    stride: Int,
    crossinline isPresent: (state: LocalSearchState, idx: Int) -> Boolean,
) {
    if (vars.size < 2) return
    attemptMoves(cap, stride) {
        val ai = state.rng.nextInt(vars.size)
        val bi = state.rng.nextInt(vars.size)
        val a = vars[ai]
        val b = vars[bi]
        if (a == b) return@attemptMoves false
        if (!isPresent(state, ai) || !isPresent(state, bi)) return@attemptMoves false
        val va = state.assignment.intValue(a)
        val vb = state.assignment.intValue(b)
        if (va == vb) return@attemptMoves false
        if (vb !in state.rootDomains[a] || va !in state.rootDomains[b]) return@attemptMoves false
        sink.addCompound(listOf(Move.IntSet(a, vb), Move.IntSet(b, va)))
        true
    }
}
