package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntArrayList

// The bits of a word as a list over shared [List] segments.
internal class BitVectorSlice<T> private constructor(private val tree: SliceTree<List<T>>) : AbstractList<T>() {
    override val size: Int get() = tree.size

    override fun get(index: Int): T = tree.read(index) { source, at -> source[at] }

    override fun iterator(): Iterator<T> = SliceIterator(tree)

    private class SliceIterator<T>(root: SliceTree<List<T>>) : Iterator<T> {
        private val stack = ArrayList<SliceTree<List<T>>>(root.height + 1)
        private var currentLeaf: SliceTree.Leaf<List<T>>? = null
        private var cursor = 0
        private var limit = 0

        init {
            descendLeft(root)
        }

        private fun descendLeft(start: SliceTree<List<T>>) {
            var node = start
            while (node is SliceTree.Branch) {
                stack.add(node.high)
                node = node.low
            }
            val leaf = node as SliceTree.Leaf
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
        private fun <T> treeOf(bits: List<T>): SliceTree<List<T>> =
            (bits as? BitVectorSlice<T>)?.tree ?: SliceTree.Leaf(bits, 0, bits.size)

        fun <T> concat(high: List<T>, low: List<T>, step: () -> Unit): BitVectorSlice<T> =
            BitVectorSlice(SliceTree.concat(treeOf(high), treeOf(low), step))

        // MSB-first [parts] concatenated into an LSB-first bit list without copying prefixes.
        fun <T> concatAll(parts: List<List<T>>, step: () -> Unit): BitVectorSlice<T> =
            BitVectorSlice(SliceTree.concatAll(parts.map { treeOf(it) }, step))

        fun <T> extract(value: List<T>, high: Int, low: Int, step: () -> Unit): BitVectorSlice<T> =
            BitVectorSlice(treeOf(value).extract(high, low, step))
    }
}

// The literals of a word over shared `IntArray` segments, which hold them unboxed.
@InternalKlauseApi
typealias IntBitSlice = SliceTree<IntArray>

@InternalKlauseApi
fun intBitSliceOf(bits: IntArray): IntBitSlice {
    require(bits.isNotEmpty())
    return SliceTree.Leaf(bits, 0, bits.size)
}

@InternalKlauseApi
fun IntBitSlice.asIntArrayOrNull(): IntArray? =
    (this as? SliceTree.Leaf)?.takeIf { it.offset == 0 && it.size == it.source.size }?.source

@InternalKlauseApi
inline fun IntBitSlice.forEachBit(action: (Int) -> Unit) = forEachLeaf(onBranch = {}) { leaf ->
    val source = leaf.source
    for (i in leaf.offset until leaf.offset + leaf.size) action(source[i])
}

@InternalKlauseApi
inline fun IntBitSlice.allBits(predicate: (Int) -> Boolean): Boolean {
    forEachBit { if (!predicate(it)) return false }
    return true
}

@InternalKlauseApi
fun IntBitSlice.toIntArray(step: () -> Unit): IntArray {
    val out = IntArrayList()
    forEachLeaf(step) { leaf ->
        var at = leaf.offset
        val end = leaf.offset + leaf.size
        while (at < end) {
            step()
            val chunkEnd = at + minOf(end - at, INT_BIT_SLICE_COPY_POLL_CADENCE)
            while (at < chunkEnd) out.add(leaf.source[at++])
        }
    }
    return out.toIntArray()
}
