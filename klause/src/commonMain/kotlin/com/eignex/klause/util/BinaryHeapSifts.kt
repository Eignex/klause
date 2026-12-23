package com.eignex.klause.util

// Sifts over an implicit binary heap whose root is position 0. [precedes] states that the entry at its first
// position belongs strictly nearer the root than the entry at its second; [visit] runs once per level examined.
internal inline fun siftHeapUp(
    start: Int,
    precedes: (Int, Int) -> Boolean,
    swap: (Int, Int) -> Unit,
    visit: () -> Unit = {},
) {
    var position = start
    while (position > 0) {
        visit()
        val parent = (position - 1) ushr 1
        if (!precedes(position, parent)) break
        swap(position, parent)
        position = parent
    }
}

internal inline fun siftHeapDown(
    start: Int,
    size: Int,
    precedes: (Int, Int) -> Boolean,
    swap: (Int, Int) -> Unit,
    visit: () -> Unit = {},
) {
    var position = start
    while (true) {
        visit()
        val left = 2 * position + 1
        if (left >= size) break
        val right = left + 1
        val child = if (right < size && precedes(right, left)) right else left
        if (!precedes(child, position)) break
        swap(position, child)
        position = child
    }
}
