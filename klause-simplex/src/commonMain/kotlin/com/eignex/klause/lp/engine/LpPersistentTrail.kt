package com.eignex.klause.lp.engine

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal const val CHUNK_SHIFT = 5
internal const val CHUNK_SIZE = 1 shl CHUNK_SHIFT
internal const val CHUNK_MASK = CHUNK_SIZE - 1

internal fun rootShiftFor(size: Int): Int {
    var shift = 0
    while (size > CHUNK_SIZE && shift + CHUNK_SHIFT < Int.SIZE_BITS && ((size - 1) ushr (shift + CHUNK_SHIFT)) > 0) {
        shift += CHUNK_SHIFT
    }
    return shift
}

internal fun nodeLength(size: Int, base: Int, shift: Int): Int =
    minOf(CHUNK_SIZE, ((size - base - 1) ushr shift) + 1)

private fun Array<Any?>.allNull(): Boolean {
    for (entry in this) if (entry != null) return false
    return true
}

// The distinct values of `at` over `0 until count`, ascending.
internal inline fun distinctAscending(count: Int, at: (Int) -> Int): IntArray {
    if (count == 0) return IntArray(0)
    if (count == 1) return intArrayOf(at(0))
    val seen = IntHashSet(count)
    val values = IntArrayList(count)
    for (index in 0 until count) {
        val value = at(index)
        if (seen.add(value)) values.add(value)
    }
    return values.toIntArray().also { it.sort() }
}

// Persistent per-column stack of strictly tightening bound assertions. Indices increase strictly
// from the declared root (-1) upward, so unwinding to a retained prefix restores the exact active
// bound without rescanning earlier assertions.
internal class LpBoundNode(
    val assertion: LpBoundAssertion,
    val index: Int,
    val previous: LpBoundNode?,
) {
    fun unwindTo(retainedSize: Int): LpBoundNode? {
        var current: LpBoundNode? = this
        while (current != null && current.index >= retainedSize) {
            current = current.previous
        }
        return current
    }
}

internal fun LpBoundNode?.tighten(assertion: LpBoundAssertion, index: Int): LpBoundNode =
    if (this == null || assertion.side.strongerThan(this.assertion.side, assertion.upper)) {
        LpBoundNode(assertion, index, this)
    } else {
        this
    }

// Persistent 32-ary tree. A missing subtree represents a whole chunk of null entries.
internal sealed class LpChunkList<T>(
    final override val size: Int,
    protected val rootShift: Int,
    protected val root: Array<Any?>?,
) : AbstractList<T>(), RandomAccess {
    @Suppress("UNCHECKED_CAST")
    final override fun get(index: Int): T {
        if (index !in 0 until size) throw IndexOutOfBoundsException("index=$index size=$size")
        var node = root ?: return null as T
        var shift = rootShift
        while (shift > 0) {
            node = (node[(index ushr shift) and CHUNK_MASK] as Array<Any?>?) ?: return null as T
            shift -= CHUNK_SHIFT
        }
        return node[index and CHUNK_MASK] as T
    }

    final override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is LpChunkList<*>) return super.equals(other)
        return size == other.size && nodesEqual(root, other.root, rootShift)
    }

    final override fun hashCode(): Int = super.hashCode()

    @Suppress("UNCHECKED_CAST")
    private fun nodesEqual(a: Array<Any?>?, b: Array<Any?>?, shift: Int): Boolean {
        if (a === b) return true
        if (a == null || b == null) return false
        if (shift == 0) return a.contentEquals(b)
        for (i in a.indices) {
            if (!nodesEqual(a[i] as Array<Any?>?, b[i] as Array<Any?>?, shift - CHUNK_SHIFT)) return false
        }
        return true
    }

    // Only an append can extend a chunk. A column edit can empty one and release the entire path.
    @Suppress("UNCHECKED_CAST")
    protected fun replaceEntry(
        node: Array<Any?>?,
        shift: Int,
        base: Int,
        newSize: Int,
        index: Int,
        value: T,
    ): Array<Any?>? {
        val slot = (index ushr shift) and CHUNK_MASK
        val old = node?.getOrNull(slot)
        val entry = if (shift == 0) value else replaceEntry(
            old as Array<Any?>?, shift - CHUNK_SHIFT, base + (slot shl shift), newSize, index, value,
        )
        if (entry === old) return node
        val len = nodeLength(newSize, base, shift)
        val copied = node?.copyOf(len) ?: arrayOfNulls<Any?>(len)
        copied[slot] = entry
        return if (entry == null && copied.allNull()) null else copied
    }
}

internal class LpColumnArray<T> private constructor(
    size: Int,
    rootShift: Int,
    root: Array<Any?>?,
) : LpChunkList<T>(size, rootShift, root) {
    fun with(index: Int, value: T): LpColumnArray<T> {
        require(index in 0 until size)
        val updated = replaceEntry(root, rootShift, 0, size, index, value)
        return if (updated === root) this else LpColumnArray(size, rootShift, updated)
    }

    // Applies updates for sorted distinct indices in one pass, copying each touched chunk at most once.
    fun withSorted(indices: IntArray, values: Array<out T>): LpColumnArray<T> {
        require(indices.size == values.size)
        if (indices.isEmpty()) return this
        if (indices.size == 1) return with(indices[0], values[0])
        val updated = setRange(root, rootShift, 0, indices, values, 0, indices.size)
        return if (updated === root) this else LpColumnArray(size, rootShift, updated)
    }

    @Suppress("UNCHECKED_CAST")
    private fun setRange(
        node: Array<Any?>?,
        shift: Int,
        base: Int,
        indices: IntArray,
        values: Array<out T>,
        from: Int,
        to: Int,
    ): Array<Any?>? {
        var copied: Array<Any?>? = null
        var wroteNull = false
        var pos = from
        while (pos < to) {
            val slot = (indices[pos] ushr shift) and CHUNK_MASK
            val oldChild = (copied ?: node)?.get(slot)
            var end = pos + 1
            val newChild = if (shift == 0) {
                values[pos]
            } else {
                while (end < to && ((indices[end] ushr shift) and CHUNK_MASK) == slot) end++
                setRange(
                    oldChild as Array<Any?>?, shift - CHUNK_SHIFT, base + (slot shl shift), indices, values, pos, end,
                )
            }
            if (newChild !== oldChild) {
                val target = copied ?: (node?.copyOf() ?: arrayOfNulls(nodeLength(size, base, shift)))
                    .also { copied = it }
                target[slot] = newChild
                if (newChild == null) wroteNull = true
            }
            pos = end
        }
        val result = copied ?: return node
        return if (wroteNull && result.allNull()) null else result
    }

    companion object {
        fun <T> build(size: Int, valueAt: (Int) -> T): LpColumnArray<T> {
            require(size >= 0)
            if (size == 0) return LpColumnArray(0, 0, null)
            val shift = rootShiftFor(size)
            return LpColumnArray(size, shift, buildNode(size, shift, 0, valueAt))
        }

        private fun <T> buildNode(size: Int, shift: Int, base: Int, valueAt: (Int) -> T): Array<Any?>? {
            val len = nodeLength(size, base, shift)
            var node: Array<Any?>? = null
            for (i in 0 until len) {
                val child = if (shift == 0) valueAt(base + i) else {
                    buildNode(size, shift - CHUNK_SHIFT, base + (i shl shift), valueAt)
                }
                if (child != null) {
                    val target = node ?: arrayOfNulls<Any?>(len).also { node = it }
                    target[i] = child
                }
            }
            return node
        }

        fun forEachDiffPair(
            firstA: LpColumnArray<*>,
            firstB: LpColumnArray<*>,
            secondA: LpColumnArray<*>,
            secondB: LpColumnArray<*>,
            action: (Int) -> Boolean,
        ): Boolean {
            val size = firstA.size
            require(size == firstB.size && size == secondA.size && size == secondB.size)
            if (size == 0 || (firstA.root === firstB.root && secondA.root === secondB.root)) return true
            return diffPairNodes(
                firstA.root,
                firstB.root,
                secondA.root,
                secondB.root,
                firstA.rootShift,
                0,
                size,
                action,
            )
        }

        @Suppress("UNCHECKED_CAST")
        private fun diffPairNodes(
            a1: Array<Any?>?,
            b1: Array<Any?>?,
            a2: Array<Any?>?,
            b2: Array<Any?>?,
            shift: Int,
            base: Int,
            size: Int,
            action: (Int) -> Boolean,
        ): Boolean {
            val len = nodeLength(size, base, shift)
            if (shift == 0) {
                for (i in 0 until len) {
                    if ((a1?.get(i) !== b1?.get(i) || a2?.get(i) !== b2?.get(i)) && !action(base + i)) {
                        return false
                    }
                }
                return true
            }
            val childShift = shift - CHUNK_SHIFT
            for (i in 0 until len) {
                val cA1 = a1?.get(i) as Array<Any?>?
                val cB1 = b1?.get(i) as Array<Any?>?
                val cA2 = a2?.get(i) as Array<Any?>?
                val cB2 = b2?.get(i) as Array<Any?>?
                if ((cA1 !== cB1 || cA2 !== cB2) &&
                    !diffPairNodes(cA1, cB1, cA2, cB2, childShift, base + (i shl shift), size, action)
                ) {
                    return false
                }
            }
            return true
        }
    }
}

// Persistent append/truncate 32-ary vector for active bound assertions. Truncation trims right-edge
// chunks so popped assertions are immediately unreferenced.
internal class LpAssertionTrail private constructor(
    size: Int,
    rootShift: Int,
    root: Array<Any?>?,
) : LpChunkList<LpBoundAssertion>(size, rootShift, root) {
    fun append(item: LpBoundAssertion): LpAssertionTrail {
        val newSize = size + 1
        val newShift = rootShiftFor(newSize)
        val raised = raiseRoot(newShift)
        val updated = replaceEntry(raised, newShift, 0, newSize, size, item)
        return LpAssertionTrail(newSize, newShift, updated)
    }

    fun appendAll(items: List<LpBoundAssertion>, count: Int = items.size): LpAssertionTrail {
        require(count in 0..items.size)
        if (count == 0) return this
        if (count == 1) return append(items[0])
        val newSize = size + count
        val newShift = rootShiftFor(newSize)
        val raised = raiseRoot(newShift)
        val updated = appendRange(raised, newShift, 0, newSize, items)
        return LpAssertionTrail(newSize, newShift, updated)
    }

    fun truncate(newSize: Int): LpAssertionTrail {
        require(newSize in 0..size)
        if (newSize == size) return this
        if (newSize == 0) return EMPTY
        val newShift = rootShiftFor(newSize)
        return LpAssertionTrail(newSize, newShift, trimRight(rootAt(newShift), newShift, newSize))
    }

    fun sharedPrefix(other: LpAssertionTrail): Int {
        if (this === other) return size
        val limit = minOf(size, other.size)
        if (limit == 0) return 0
        val commonShift = rootShiftFor(limit)
        return sharedPrefixNode(rootAt(commonShift), other.rootAt(commonShift), commonShift, limit)
    }

    @Suppress("UNCHECKED_CAST")
    private fun rootAt(targetShift: Int): Array<Any?> {
        var node = checkNotNull(root)
        var shift = rootShift
        while (shift > targetShift) {
            node = node[0] as Array<Any?>
            shift -= CHUNK_SHIFT
        }
        return node
    }

    private fun raiseRoot(targetShift: Int): Array<Any?>? {
        var raised = root ?: return null
        var shift = rootShift
        while (shift < targetShift) {
            raised = arrayOf<Any?>(raised)
            shift += CHUNK_SHIFT
        }
        return raised
    }

    @Suppress("UNCHECKED_CAST")
    private fun appendRange(
        node: Array<Any?>?,
        shift: Int,
        base: Int,
        newSize: Int,
        items: List<LpBoundAssertion>,
    ): Array<Any?> {
        val len = nodeLength(newSize, base, shift)
        val copied = if (node == null) arrayOfNulls(len) else node.copyOf(len)
        val start = maxOf(0, size - base) ushr shift
        if (shift == 0) {
            for (i in start until len) copied[i] = items[base + i - size]
        } else {
            for (slot in start until len) {
                copied[slot] = appendRange(
                    copied[slot] as Array<Any?>?, shift - CHUNK_SHIFT, base + (slot shl shift), newSize, items,
                )
            }
        }
        return copied
    }

    @Suppress("UNCHECKED_CAST")
    private fun trimRight(node: Array<Any?>, shift: Int, newSize: Int): Array<Any?> {
        val lastSlot = ((newSize - 1) ushr shift) and CHUNK_MASK
        val targetLen = lastSlot + 1
        if (shift == 0) {
            return if (targetLen == node.size) node else node.copyOf(targetLen)
        }
        val oldLast = node[lastSlot] as Array<Any?>
        val newLast = trimRight(oldLast, shift - CHUNK_SHIFT, newSize)
        if (targetLen == node.size && newLast === oldLast) return node
        val trimmed = node.copyOf(targetLen)
        trimmed[lastSlot] = newLast
        return trimmed
    }

    companion object {
        val EMPTY = LpAssertionTrail(0, 0, null)

        fun of(list: List<LpBoundAssertion>): LpAssertionTrail = when {
            list is LpAssertionTrail -> list
            list.isEmpty() -> EMPTY
            else -> EMPTY.appendAll(list, list.size)
        }

        @Suppress("UNCHECKED_CAST")
        private fun sharedPrefixNode(a: Array<Any?>, b: Array<Any?>, shift: Int, limit: Int): Int {
            if (a === b) return limit
            if (shift == 0) {
                var i = 0
                while (i < limit && a[i] === b[i]) i++
                return i
            }
            val childSpan = 1 shl shift
            var matched = 0
            var slot = 0
            while (matched < limit) {
                val childA = a[slot] as Array<Any?>
                val childB = b[slot] as Array<Any?>
                val childLimit = minOf(childSpan, limit - matched)
                if (childA === childB) {
                    matched += childLimit
                } else {
                    return matched + sharedPrefixNode(childA, childB, shift - CHUNK_SHIFT, childLimit)
                }
                slot++
            }
            return matched
        }
    }
}

// Persistent skew-binary random-access stack of scope assertion marks.
// Push is O(1) time and allocates one node while sharing the entire prefix;
// random lookup and truncation to any depth take O(log depth) time without allocation.
internal class LpScopeMarks private constructor(
    val size: Int,
    private val value: Int,
    private val prev: LpScopeMarks?,
    private val jump: LpScopeMarks?,
) {
    fun lastMark(): Int {
        if (size == 0) throw NoSuchElementException("Empty scope marks")
        return value
    }

    fun push(mark: Int): LpScopeMarks {
        check(size < Int.MAX_VALUE)
        val nextJump = if (jump != null && jump.jump != null && size - jump.size == jump.size - jump.jump.size) {
            jump.jump
        } else {
            this
        }
        return LpScopeMarks(size + 1, mark, prev = this, jump = nextJump)
    }

    fun pop(): LpScopeMarks {
        if (size == 0) throw NoSuchElementException("Empty scope marks")
        return checkNotNull(prev)
    }

    operator fun get(index: Int): Int {
        if (index !in 0 until size) throw IndexOutOfBoundsException("index=$index size=$size")
        return truncate(index + 1).value
    }

    fun truncate(newSize: Int): LpScopeMarks {
        require(newSize in 0..size)
        if (newSize == 0) return EMPTY
        var current = this
        while (current.size > newSize) {
            val target = current.jump
            current = if (target != null && target.size >= newSize) target else checkNotNull(current.prev)
        }
        return current
    }

    fun isMonotoneWithin(limit: Int): Boolean {
        var upper = limit
        var current = this
        while (current.size > 0) {
            val mark = current.value
            if (mark < 0 || mark > upper) return false
            upper = mark
            current = checkNotNull(current.prev)
        }
        return true
    }

    fun toIntArray(): IntArray {
        if (size == 0) return EMPTY_SCOPE_MARKS
        val out = IntArray(size)
        var current = this
        for (i in size - 1 downTo 0) {
            out[i] = current.value
            current = checkNotNull(current.prev)
        }
        return out
    }

    fun toList(): List<Int> = if (size == 0) emptyList() else toIntArray().asList()

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is LpScopeMarks || size != other.size) return false
        var left = this
        var right: LpScopeMarks = other
        while (left !== right) {
            if (left.value != right.value) return false
            left = checkNotNull(left.prev)
            right = checkNotNull(right.prev)
        }
        return true
    }

    override fun hashCode(): Int {
        var result = size
        var current = this
        while (current.size > 0) {
            result = 31 * result + current.value
            current = checkNotNull(current.prev)
        }
        return result
    }

    companion object {
        private val EMPTY_SCOPE_MARKS = intArrayOf()

        val EMPTY = LpScopeMarks(size = 0, value = 0, prev = null, jump = null)

        fun of(marks: List<Int>): LpScopeMarks {
            if (marks.isEmpty()) return EMPTY
            var result = EMPTY
            for (mark in marks) result = result.push(mark)
            return result
        }
    }
}
