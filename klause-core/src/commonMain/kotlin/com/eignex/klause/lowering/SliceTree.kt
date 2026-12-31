package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi

// Persistent AVL-balanced rope over segments of backing [S] sources, so nested concatenations and extractions
// share them without copying intermediate prefixes. It never reads an element: its owner knows how.

@InternalKlauseApi
sealed class SliceTree<S> {
    abstract val size: Int
    abstract val height: Int

    inline fun <R> read(index: Int, element: (S, Int) -> R): R {
        if (index !in 0 until size) throw IndexOutOfBoundsException("bit index $index out of bounds for width $size")
        var current: SliceTree<S> = this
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
        return element(leaf.source, leaf.offset + offset)
    }

    // Visits the segments from the lowest index up.
    inline fun forEachLeaf(onBranch: () -> Unit, action: (Leaf<S>) -> Unit) {
        if (this is Leaf) {
            action(this)
            return
        }
        val stack = ArrayList<SliceTree<S>>(height + 1)
        stack.add(this)
        while (stack.isNotEmpty()) {
            when (val node = stack.removeAt(stack.lastIndex)) {
                is Leaf -> action(node)
                is Branch -> {
                    onBranch()
                    stack.add(node.high)
                    stack.add(node.low)
                }
            }
        }
    }

    // The bits from [low] to [high], both included.
    fun extract(high: Int, low: Int, step: () -> Unit): SliceTree<S> {
        require(low >= 0 && high >= low && high < size)
        return slice(this, low, high + 1, step)
    }

    @InternalKlauseApi
    class Leaf<S>(val source: S, val offset: Int, override val size: Int) : SliceTree<S>() {
        override val height: Int get() = 0
    }

    @InternalKlauseApi
    class Branch<S>(
        val low: SliceTree<S>,
        val high: SliceTree<S>,
        override val height: Int,
        override val size: Int,
    ) : SliceTree<S>()

    @InternalKlauseApi
    companion object {
        // MSB-first [parts] concatenated into an LSB-first slice without copying prefixes.
        fun <S> concatAll(parts: List<SliceTree<S>>, step: () -> Unit): SliceTree<S> {
            require(parts.isNotEmpty())
            var total = 0L
            for (part in parts) {
                step()
                require(part.size > 0)
                total += part.size.toLong()
                require(total <= Int.MAX_VALUE.toLong())
            }
            return buildBalanced(parts, 0, parts.lastIndex, step)
        }

        fun <S> concat(high: SliceTree<S>, low: SliceTree<S>, step: () -> Unit): SliceTree<S> {
            require(high.size > 0 && low.size > 0)
            require(high.size <= Int.MAX_VALUE - low.size)
            return join(low, high, step)
        }

        private fun <S> buildBalanced(
            parts: List<SliceTree<S>>,
            start: Int,
            end: Int,
            step: () -> Unit,
        ): SliceTree<S> {
            if (start == end) {
                step()
                return parts[start]
            }
            val mid = (start + end) ushr 1
            val lowPart = buildBalanced(parts, mid + 1, end, step)
            val highPart = buildBalanced(parts, start, mid, step)
            return join(lowPart, highPart, step)
        }

        private fun <S> branch(low: SliceTree<S>, high: SliceTree<S>): Branch<S> = Branch(
            low = low,
            high = high,
            height = maxOf(low.height, high.height) + 1,
            size = low.size + high.size,
        )

        private fun <S> balance(low: SliceTree<S>, high: SliceTree<S>): SliceTree<S> = when {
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

        private fun <S> join(low: SliceTree<S>, high: SliceTree<S>, step: () -> Unit): SliceTree<S> {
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

        private fun <S> slice(node: SliceTree<S>, start: Int, end: Int, step: () -> Unit): SliceTree<S> {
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
