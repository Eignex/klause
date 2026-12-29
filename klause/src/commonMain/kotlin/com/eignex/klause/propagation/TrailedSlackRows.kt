package com.eignex.klause.propagation

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// Pseudo-Boolean rows whose slack and prefix follow the trail.
internal abstract class TrailedSlackRows(protected val state: PropagationState) : Trailed {
    // Reversible trail of `slack` (non-negative row id) and `prefix` (bitwise inverted row id) updates, batched per
    // propagation step.
    protected val undoRowId = IntArrayList()
    protected val undoOldValue = LongArrayList()
    protected val undoFrameStart = IntArrayList()

    protected fun logSlack(rowId: Int, oldSlack: Long) {
        if (!state.undoLogging) return
        undoRowId.add(rowId)
        undoOldValue.add(oldSlack)
    }

    protected fun logPrefix(rowId: Int, oldPrefix: Int) {
        if (!state.undoLogging) return
        undoRowId.add(rowId.inv())
        undoOldValue.add(oldPrefix.toLong())
    }

    protected fun commitUndoFrame(startUndo: Int) {
        if (undoRowId.size > startUndo) {
            undoFrameStart.add(startUndo)
            state.logReversible(this)
        }
    }

    // Commits the updates `block` logs as one frame, however it leaves.
    protected inline fun undoFrame(block: () -> Unit) {
        val startUndo = undoRowId.size
        try {
            block()
        } finally {
            commitUndoFrame(startUndo)
        }
    }

    // Undoes the newest frame, latest update first.
    protected inline fun restoreFrame(restoreSlack: (Int, Long) -> Unit, restorePrefix: (Int, Int) -> Unit) {
        val frameIdx = undoFrameStart.size - 1
        val target = undoFrameStart[frameIdx]
        undoFrameStart.truncateTo(frameIdx)
        var i = undoRowId.size - 1
        while (i >= target) {
            val encoded = undoRowId[i]
            val value = undoOldValue[i]
            if (encoded >= 0) restoreSlack(encoded, value) else restorePrefix(encoded.inv(), value.toInt())
            i--
        }
        undoRowId.truncateTo(target)
        undoOldValue.truncateTo(target)
    }

    protected fun stopRequested(cancellation: ExecutionControl, count: Int, floor: Int): Boolean {
        if (cancellation === ExecutionControl.Never || count < floor) return false
        val due = cancellation.stopPolling?.due(1) ?: ((count and NATIVE_CANCEL_POLL_MASK) == 0)
        return due && cancellation()
    }
}
