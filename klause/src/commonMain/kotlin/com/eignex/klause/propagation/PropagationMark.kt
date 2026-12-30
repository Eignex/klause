package com.eignex.klause.propagation

// Where propagation stood when a pass paused. A deduction, an undo or a change of level moves it.
internal class PropagationMark {
    private var trail = 0
    private var propagations = 0L
    private var level = 0
    private var logging = false
    private var boolPins = 0
    private var dirtyInts = 0
    private var dirtyBools = 0

    fun set(state: PropagationState) {
        trail = state.undo.size
        propagations = state.propagations
        level = state.currentLevel
        logging = state.undoLogging
        boolPins = state.boolPinOrder.size
        dirtyInts = state.dirtyInts.size
        dirtyBools = state.dirtyBools.size
    }

    // Without an undo log only the dirty lists show a changed domain.
    fun holds(state: PropagationState): Boolean = state.propagations == propagations && state.undo.size == trail &&
        state.currentLevel == level && state.undoLogging == logging && state.boolPinOrder.size == boolPins &&
        (logging || (state.dirtyInts.size == dirtyInts && state.dirtyBools.size == dirtyBools))

    // Whether propagation only went forward from here, in the same level.
    fun precedes(state: PropagationState): Boolean =
        state.currentLevel == level && state.undoLogging == logging && state.undo.size >= trail
}

// Holds a paused scan while its row waits behind other factors. A moved mark invalidates the scan's partial
// activity. Trailing the slot instead of the scan releases the buffers of a finished pass.
internal abstract class PausedScan<S : Any> : Trailed {
    private var pending: S? = null
    private val mark = PropagationMark()

    protected val hasPending: Boolean get() = pending != null

    fun resume(state: PropagationState): S? {
        if (!mark.holds(state)) restore()
        return pending
    }

    open fun park(state: PropagationState, scan: S) {
        if (pending == null && state.undoLogging) state.logReversible(this)
        pending = scan
        mark.set(state)
    }

    override fun restore() {
        pending = null
    }
}
