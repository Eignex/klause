package com.eignex.klause.localsearch

/**
 * Optional capability for invariants that can compute exact critical jump targets (breakpoints) for a single
 * variable without scanning all variables of the constraint. Used by Feasibility Jump and critical-move search
 * to jump directly to constraint boundaries across wide, open, and continuous domains.
 */
internal interface VariableJumpInvariant {
    fun proposeIntJumps(state: LocalSearchState, factorId: Int, intVar: Int, sink: MoveSink) {}

    fun proposeRealJumps(state: LocalSearchState, factorId: Int, realVar: Int, sink: MoveSink) {}
}
