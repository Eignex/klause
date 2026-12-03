package com.eignex.klause.propagation

import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.storage.borrowBackingArray

internal fun PropagationState.trackIntegerRowPublication(index: Int, level: Int) {
    val row = learned.store[index] as LearnedIntegerPropagator
    row.trackPublication()
    val stack = integerRowPublicationStack ?: LongArrayList().also { integerRowPublicationStack = it }
    if (stack.size == stack.borrowBackingArray().size) work += stack.size.toLong() * 2L + 1L
    work++
    stack.add((level.toLong() shl Int.SIZE_BITS) or index.toLong())
    integerRowPublicationScopes++
}

internal fun PropagationState.endIntegerRowPublicationScopes(level: Int) {
    val stack = integerRowPublicationStack ?: return
    // A lower-level publication is possible only after the deeper scopes have ended.
    while (!stack.isEmpty() && (stack.last() ushr Int.SIZE_BITS).toInt() > level) {
        val index = stack.last().toInt()
        stack.truncateTo(stack.size - 1)
        work++
        if (retiredLearnedFactor(baseFactorCount + index)) continue
        val row = learned.store[index] as LearnedIntegerPropagator
        if (row.endPublication()) {
            integerRowPublicationCarries++
        } else {
            integerRowPublicationExits++
        }
    }
    if (stack.isEmpty()) integerRowPublicationStack = null
}

internal fun PropagationState.remapIntegerRowPublicationScopes(remap: IntArray) {
    val stack = integerRowPublicationStack ?: return
    var write = 0
    for (read in 0 until stack.size) {
        val entry = stack[read]
        val index = remap[entry.toInt()]
        work += 2L
        if (index >= 0) {
            stack[write++] = (entry ushr Int.SIZE_BITS shl Int.SIZE_BITS) or index.toLong()
            work++
        }
    }
    stack.truncateTo(write)
    if (stack.isEmpty()) integerRowPublicationStack = null
}
