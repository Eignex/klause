package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.cleanupOnFailure

@InternalKlauseApi
class LpWorkingModel(val source: LpExactState, auxiliary: ExactLpModel) {
    val state = LpExactState(auxiliary)
}

@InternalKlauseApi
class LpWorkingScope internal constructor(
    private val source: LpExactState,
    private val owner: LpScopedSolver,
) {
    private var closed = false

    val solver: LpScopedSolver
        get() {
            check(!closed) { "working scope is closed" }
            return owner
        }

    fun replaceState(next: LpWorkingModel): Boolean {
        solver.requireAvailable()
        require(next.source === source) { "working revision belongs to another source" }
        return cleanupOnFailure({ close() }) { owner.resetRoot(next.state) }
    }

    internal fun close() {
        if (closed) return
        closed = true
        owner.close()
    }
}
