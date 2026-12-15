package com.eignex.klause.propagation

import com.eignex.util.collections.IntArrayList

// A pop only reverts pins, so the watch-on-a-non-false-literal invariant survives without undoing watches.
internal class BoolWatcherIndex(numBoolVars: Int, baseFactorCount: Int = 0) {
    val postings = arrayOfNulls<BoolWatchPosting>(2 * numBoolVars)

    // Positions give swap-pop removal. The remover verifies each recorded position before using it.
    var pos = BoolWatchPositionIndex(baseFactorCount)
}

internal class BoolWatchPosting {
    val factors = IntArrayList(initialCapacity = 2)

    // A true blocker proves the aligned factor satisfied and lets the wakeup skip it.
    val blockers = IntArrayList(initialCapacity = 2)
}

internal fun PropagationState.ensureBoolWatchPosting(literal: Int, preparation: Boolean = false): BoolWatchPosting {
    val postings = watches.postings
    postings[literal]?.let { return it }
    // Two two-slot lists, their posting and the directory entry.
    if (preparation) preparationIndexWork += 8L else work += 8L
    return BoolWatchPosting().also { postings[literal] = it }
}
