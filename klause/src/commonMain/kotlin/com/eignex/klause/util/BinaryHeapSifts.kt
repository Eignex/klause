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
    val firstLeaf = size ushr 1
    var position = start
    while (true) {
        visit()
        if (position >= firstLeaf) break
        val left = 2 * position + 1
        val right = left + 1
        val child = if (right < size && precedes(right, left)) right else left
        if (!precedes(child, position)) break
        swap(position, child)
        position = child
    }
}

// Orders positions 0 until [size] ascending in place, unstably. [follows] states that the entry at its first position
// belongs after the entry at its second; [visit] runs once per level examined and once per entry placed.
internal inline fun heapSort(
    size: Int,
    follows: (Int, Int) -> Boolean,
    swap: (Int, Int) -> Unit,
    visit: () -> Unit = {},
) {
    // One descent for both phases keeps the inlined sift from being emitted twice.
    var root = size ushr 1
    var end = size
    while (end > 1) {
        if (root > 0) {
            root--
        } else {
            visit()
            swap(0, --end)
        }
        siftHeapDown(root, end, follows, swap, visit)
    }
}

// Inserts [id] into the heap of the first [size] entries, which keeps the least [key] at position 0.
internal inline fun heapInsert(heap: IntArray, size: Int, id: Int, key: (Int) -> Int) {
    val inserted = key(id)
    var position = size
    while (position > 0) {
        val parent = (position - 1) ushr 1
        val above = heap[parent]
        if (key(above) <= inserted) break
        heap[position] = above
        position = parent
    }
    heap[position] = id
}

// Removes the entry of least [key] from the heap of the first [size] entries.
internal inline fun heapRemoveLeast(heap: IntArray, size: Int, key: (Int) -> Int): Int {
    val least = heap[0]
    val remaining = size - 1
    if (remaining == 0) return least
    val last = heap[remaining]
    val lastKey = key(last)
    val leaves = remaining ushr 1
    var position = 0
    while (position < leaves) {
        var child = 2 * position + 1
        var childKey = key(heap[child])
        if (child + 1 < remaining) {
            val rightKey = key(heap[child + 1])
            if (rightKey < childKey) {
                child++
                childKey = rightKey
            }
        }
        if (lastKey <= childKey) break
        heap[position] = heap[child]
        position = child
    }
    heap[position] = last
    return least
}
