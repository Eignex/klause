package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// Pseudo-Boolean rows whose slack and prefix follow the trail.
@InternalKlauseApi
abstract class TrailedSlackRows(protected val state: PropagationState) : Trailed {
    // The high word identifies a slack (row id) or prefix (inverted id). A negative low word
    // takes its value from the wide stack, even if compaction retired the corresponding row.
    private val undo = LongArrayList()
    private val wide = LongArrayList()
    private val undoFrameStart = IntArrayList()
    protected val undoSize: Int get() = undo.size

    protected fun logSlack(rowId: Int, oldSlack: Long) {
        if (!state.undoLogging) return
        val value = if (oldSlack ushr (Int.SIZE_BITS - 1) == 0L) oldSlack else {
            wide.add(oldSlack)
            0xFFFFFFFFL
        }
        undo.add((rowId.toLong() shl 32) or value)
    }

    protected fun logPrefix(rowId: Int, oldPrefix: Int) {
        if (!state.undoLogging) return
        undo.add((rowId.inv().toLong() shl 32) or oldPrefix.toLong())
    }

    protected fun remapUndoRows(remap: IntArray) {
        for (i in 0 until undo.size) {
            val entry = undo[i]
            val encoded = (entry shr 32).toInt()
            if (encoded == RETIRED_UNDO) continue
            val mapped = remap[if (encoded >= 0) encoded else encoded.inv()]
            val next = when {
                mapped < 0 -> RETIRED_UNDO
                encoded >= 0 -> mapped
                else -> mapped.inv()
            }
            undo[i] = (next.toLong() shl 32) or (entry and 0xFFFFFFFFL)
        }
    }

    protected fun commitUndoFrame(startUndo: Int) {
        if (undo.size > startUndo) {
            undoFrameStart.add(startUndo)
            state.logReversible(this)
        }
    }

    // Commits the updates `block` logs as one frame, however it leaves.
    internal inline fun undoFrame(block: () -> Unit) {
        val startUndo = undo.size
        try {
            block()
        } finally {
            commitUndoFrame(startUndo)
        }
    }

    // Undoes the newest frame, latest update first.
    internal inline fun restoreFrame(restoreSlack: (Int, Long) -> Unit, restorePrefix: (Int, Int) -> Unit) {
        val frameIdx = undoFrameStart.size - 1
        val target = undoFrameStart[frameIdx]
        undoFrameStart.truncateTo(frameIdx)
        var i = undo.size - 1
        var wideSize = wide.size
        while (i >= target) {
            val entry = undo[i--]
            val encoded = (entry shr 32).toInt()
            val word = entry.toInt()
            val value = if (word < 0) wide[--wideSize] else word.toLong()
            if (encoded == RETIRED_UNDO) continue
            if (encoded >= 0) restoreSlack(encoded, value) else restorePrefix(encoded.inv(), word)
        }
        undo.truncateTo(target)
        wide.truncateTo(wideSize)
    }

    protected fun stopRequested(cancellation: ExecutionControl, count: Int, floor: Int): Boolean {
        if (cancellation === ExecutionControl.Never || count < floor) return false
        val due = cancellation.stopPolling?.due(1) ?: ((count and NATIVE_CANCEL_POLL_MASK) == 0)
        return due && cancellation()
    }
}

private const val RETIRED_UNDO = Int.MIN_VALUE
