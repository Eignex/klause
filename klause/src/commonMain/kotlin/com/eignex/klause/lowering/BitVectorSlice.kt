package com.eignex.klause.lowering

import com.eignex.util.collections.IntArrayList

// Persistent AVL-balanced rope of slices over [List] segments so nested bit-vector concatenations
// and extractions share backing segments without copying intermediate prefixes.
internal sealed class BitVectorSlice<T> : AbstractList<T>() {
    internal abstract val height: Int

    override fun get(index: Int): T {
        if (index !in 0 until size) throw IndexOutOfBoundsException("bit index $index out of bounds for width $size")
        var current: BitVectorSlice<T> = this
        var offset = index
        while (current is Branch) {
            val lowSize = current.low.size
            if (offset < lowSize) {
                current = current.low
            } else {
                offset -= lowSize
                current = current.high
            }
        }
        val leaf = current as Leaf
        return leaf.source[leaf.offset + offset]
    }

    override fun iterator(): Iterator<T> = SliceIterator(this)

    internal class Leaf<T>(
        val source: List<T>,
        val offset: Int,
        override val size: Int,
    ) : BitVectorSlice<T>() {
        override val height: Int get() = 0
    }

    internal class Branch<T>(
        val low: BitVectorSlice<T>,
        val high: BitVectorSlice<T>,
        override val height: Int,
        override val size: Int,
    ) : BitVectorSlice<T>()

    private class SliceIterator<T>(root: BitVectorSlice<T>) : Iterator<T> {
        private val stack = ArrayList<BitVectorSlice<T>>(root.height + 1)
        private var currentLeaf: Leaf<T>? = null
        private var cursor = 0
        private var limit = 0

        init {
            descendLeft(root)
        }

        private fun descendLeft(start: BitVectorSlice<T>) {
            var node = start
            while (node is Branch) {
                stack.add(node.high)
                node = node.low
            }
            val leaf = node as Leaf
            currentLeaf = leaf
            cursor = leaf.offset
            limit = leaf.offset + leaf.size
        }

        override fun hasNext(): Boolean = currentLeaf != null

        override fun next(): T {
            val leaf = currentLeaf ?: throw NoSuchElementException()
            val value = leaf.source[cursor++]
            if (cursor >= limit) {
                if (stack.isEmpty()) {
                    currentLeaf = null
                } else {
                    descendLeft(stack.removeAt(stack.lastIndex))
                }
            }
            return value
        }
    }

    companion object {
        fun <T> wrap(bits: List<T>): BitVectorSlice<T> = when (bits) {
            is BitVectorSlice<T> -> bits
            else -> Leaf(bits, 0, bits.size)
        }

        fun <T> concat(high: List<T>, low: List<T>, step: () -> Unit): BitVectorSlice<T> {
            require(high.isNotEmpty() && low.isNotEmpty())
            require(high.size <= Int.MAX_VALUE - low.size)
            return join(wrap(low), wrap(high), step)
        }

        // MSB-first [parts] concatenated into an LSB-first bit list without copying prefixes.
        fun <T> concatAll(parts: List<List<T>>, step: () -> Unit): BitVectorSlice<T> {
            require(parts.isNotEmpty())
            var total = 0L
            for (part in parts) {
                step()
                require(part.isNotEmpty())
                total += part.size.toLong()
                require(total <= Int.MAX_VALUE.toLong())
            }
            return buildBalanced(parts, 0, parts.lastIndex, step)
        }

        fun <T> extract(value: List<T>, high: Int, low: Int, step: () -> Unit): BitVectorSlice<T> {
            require(low >= 0 && high >= low && high < value.size)
            return slice(wrap(value), low, high + 1, step)
        }

        private fun <T> buildBalanced(
            parts: List<List<T>>,
            start: Int,
            end: Int,
            step: () -> Unit,
        ): BitVectorSlice<T> {
            if (start == end) {
                step()
                return wrap(parts[start])
            }
            val mid = (start + end) ushr 1
            val lowPart = buildBalanced(parts, mid + 1, end, step)
            val highPart = buildBalanced(parts, start, mid, step)
            return join(lowPart, highPart, step)
        }

        private fun <T> branch(low: BitVectorSlice<T>, high: BitVectorSlice<T>): Branch<T> = Branch(
            low = low,
            high = high,
            height = maxOf(low.height, high.height) + 1,
            size = low.size + high.size,
        )

        private fun <T> balance(low: BitVectorSlice<T>, high: BitVectorSlice<T>): BitVectorSlice<T> = when {
            low.height > high.height + 1 -> {
                val left = low as Branch
                if (left.low.height >= left.high.height) {
                    branch(left.low, branch(left.high, high))
                } else {
                    val inner = left.high as Branch
                    branch(branch(left.low, inner.low), branch(inner.high, high))
                }
            }
            high.height > low.height + 1 -> {
                val right = high as Branch
                if (right.high.height >= right.low.height) {
                    branch(branch(low, right.low), right.high)
                } else {
                    val inner = right.low as Branch
                    branch(branch(low, inner.low), branch(inner.high, right.high))
                }
            }
            else -> branch(low, high)
        }

        private fun <T> join(low: BitVectorSlice<T>, high: BitVectorSlice<T>, step: () -> Unit): BitVectorSlice<T> {
            step()
            return when {
                low.height > high.height + 1 -> {
                    val left = low as Branch
                    balance(left.low, join(left.high, high, step))
                }
                high.height > low.height + 1 -> {
                    val right = high as Branch
                    balance(join(low, right.low, step), right.high)
                }
                else -> branch(low, high)
            }
        }

        private fun <T> slice(
            node: BitVectorSlice<T>,
            start: Int,
            end: Int,
            step: () -> Unit,
        ): BitVectorSlice<T> {
            step()
            if (start == 0 && end == node.size) return node
            return when (node) {
                is Leaf -> Leaf(node.source, node.offset + start, end - start)
                is Branch -> {
                    val lowSize = node.low.size
                    when {
                        end <= lowSize -> slice(node.low, start, end, step)
                        start >= lowSize -> slice(node.high, start - lowSize, end - lowSize, step)
                        else -> join(
                            slice(node.low, start, lowSize, step),
                            slice(node.high, 0, end - lowSize, step),
                            step,
                        )
                    }
                }
            }
        }
    }
}

// Primitive unboxed persistent AVL-balanced rope over `IntArray` literal slices for bit-vector
// terms, avoiding boxing and quadratic prefix copies across nested or let-bound concatenations.
internal sealed class IntBitSlice {
    abstract val size: Int
    internal abstract val height: Int

    fun asIntArrayOrNull(): IntArray? =
        (this as? Leaf)?.takeIf { it.offset == 0 && it.size == it.array.size }?.array

    operator fun get(index: Int): Int {
        if (index !in 0 until size) throw IndexOutOfBoundsException("bit index $index out of bounds for width $size")
        var current: IntBitSlice = this
        var offset = index
        while (current is Branch) {
            val lowSize = current.low.size
            if (offset < lowSize) {
                current = current.low
            } else {
                offset -= lowSize
                current = current.high
            }
        }
        val leaf = current as Leaf
        return leaf.array[leaf.offset + offset]
    }

    inline fun forEachBit(action: (Int) -> Unit) {
        if (this is Leaf) {
            val src = array
            val end = offset + size
            for (i in offset until end) action(src[i])
            return
        }
        val stack = ArrayList<IntBitSlice>(height + 1)
        stack.add(this)
        while (stack.isNotEmpty()) {
            when (val node = stack.removeAt(stack.lastIndex)) {
                is Leaf -> {
                    val src = node.array
                    val end = node.offset + node.size
                    for (i in node.offset until end) action(src[i])
                }
                is Branch -> {
                    stack.add(node.high)
                    stack.add(node.low)
                }
            }
        }
    }

    inline fun allBits(predicate: (Int) -> Boolean): Boolean {
        forEachBit { if (!predicate(it)) return false }
        return true
    }

    fun toIntArray(step: () -> Unit = {}): IntArray {
        val out = IntArrayList()
        if (this is Leaf) {
            appendLeaf(this, out, step)
            return out.toIntArray()
        }
        val stack = ArrayList<IntBitSlice>(height + 1)
        stack.add(this)
        while (stack.isNotEmpty()) {
            when (val node = stack.removeAt(stack.lastIndex)) {
                is Leaf -> appendLeaf(node, out, step)
                is Branch -> {
                    step()
                    stack.add(node.high)
                    stack.add(node.low)
                }
            }
        }
        return out.toIntArray()
    }

    private fun appendLeaf(leaf: Leaf, out: IntArrayList, step: () -> Unit) {
        var remaining = leaf.size
        var srcPos = leaf.offset
        while (remaining > 0) {
            step()
            val chunk = minOf(remaining, INT_BIT_SLICE_COPY_POLL_CADENCE)
            val end = srcPos + chunk
            for (i in srcPos until end) out.add(leaf.array[i])
            srcPos = end
            remaining -= chunk
        }
    }

    internal class Leaf(
        val array: IntArray,
        val offset: Int,
        override val size: Int,
    ) : IntBitSlice() {
        override val height: Int get() = 0
    }

    internal class Branch(
        val low: IntBitSlice,
        val high: IntBitSlice,
        override val height: Int,
        override val size: Int,
    ) : IntBitSlice()

    companion object {
        fun of(bits: IntArray): IntBitSlice {
            require(bits.isNotEmpty())
            return Leaf(bits, 0, bits.size)
        }

        // MSB-first [parts] concatenated into an LSB-first slice without copying prefixes.
        fun concatAll(parts: List<IntBitSlice>, step: () -> Unit): IntBitSlice {
            require(parts.isNotEmpty())
            var total = 0L
            for (part in parts) {
                step()
                total += part.size.toLong()
                require(total <= Int.MAX_VALUE.toLong())
            }
            return buildBalanced(parts, 0, parts.lastIndex, step)
        }

        fun extract(word: IntBitSlice, high: Int, low: Int, step: () -> Unit): IntBitSlice {
            require(low >= 0 && high >= low && high < word.size)
            return slice(word, low, high + 1, step)
        }

        private fun buildBalanced(parts: List<IntBitSlice>, start: Int, end: Int, step: () -> Unit): IntBitSlice {
            if (start == end) {
                step()
                return parts[start]
            }
            val mid = (start + end) ushr 1
            val lowPart = buildBalanced(parts, mid + 1, end, step)
            val highPart = buildBalanced(parts, start, mid, step)
            return join(lowPart, highPart, step)
        }

        private fun branch(low: IntBitSlice, high: IntBitSlice): Branch = Branch(
            low = low,
            high = high,
            height = maxOf(low.height, high.height) + 1,
            size = low.size + high.size,
        )

        private fun balance(low: IntBitSlice, high: IntBitSlice): IntBitSlice = when {
            low.height > high.height + 1 -> {
                val left = low as Branch
                if (left.low.height >= left.high.height) {
                    branch(left.low, branch(left.high, high))
                } else {
                    val inner = left.high as Branch
                    branch(branch(left.low, inner.low), branch(inner.high, high))
                }
            }
            high.height > low.height + 1 -> {
                val right = high as Branch
                if (right.high.height >= right.low.height) {
                    branch(branch(low, right.low), right.high)
                } else {
                    val inner = right.low as Branch
                    branch(branch(low, inner.low), branch(inner.high, right.high))
                }
            }
            else -> branch(low, high)
        }

        private fun join(low: IntBitSlice, high: IntBitSlice, step: () -> Unit): IntBitSlice {
            step()
            return when {
                low.height > high.height + 1 -> {
                    val left = low as Branch
                    balance(left.low, join(left.high, high, step))
                }
                high.height > low.height + 1 -> {
                    val right = high as Branch
                    balance(join(low, right.low, step), right.high)
                }
                else -> branch(low, high)
            }
        }

        private fun slice(node: IntBitSlice, start: Int, end: Int, step: () -> Unit): IntBitSlice {
            step()
            if (start == 0 && end == node.size) return node
            return when (node) {
                is Leaf -> Leaf(node.array, node.offset + start, end - start)
                is Branch -> {
                    val lowSize = node.low.size
                    when {
                        end <= lowSize -> slice(node.low, start, end, step)
                        start >= lowSize -> slice(node.high, start - lowSize, end - lowSize, step)
                        else -> join(
                            slice(node.low, start, lowSize, step),
                            slice(node.high, 0, end - lowSize, step),
                            step,
                        )
                    }
                }
            }
        }
    }
}
