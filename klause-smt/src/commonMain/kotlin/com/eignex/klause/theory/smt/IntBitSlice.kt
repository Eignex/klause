package com.eignex.klause.theory.smt

import com.eignex.util.collections.IntArrayList

// An AVL tree of literal ranges lets concatenations and extractions share intermediate words.
internal sealed class IntBitSlice {
    abstract val size: Int
    abstract val height: Int

    // Visits the segments from the lowest index up.
    private inline fun forEachLeaf(onBranch: () -> Unit, action: (Leaf) -> Unit) {
        if (this is Leaf) {
            action(this)
            return
        }
        val stack = ArrayList<IntBitSlice>(height + 1)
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
    fun extract(high: Int, low: Int, step: () -> Unit): IntBitSlice {
        require(low >= 0 && high >= low && high < size)
        return slice(this, low, high + 1, step)
    }

    inline fun forEachBit(action: (Int) -> Unit) = forEachLeaf(onBranch = {}) { leaf ->
        val source = leaf.source
        for (i in leaf.offset until leaf.offset + leaf.size) action(source[i])
    }

    fun toIntArray(step: () -> Unit): IntArray {
        val out = IntArrayList()
        forEachLeaf(step) { leaf ->
            var at = leaf.offset
            val end = leaf.offset + leaf.size
            while (at < end) {
                step()
                val chunkEnd = at + minOf(end - at, SmtTuning.INT_BIT_SLICE_COPY_POLL_CADENCE)
                while (at < chunkEnd) out.add(leaf.source[at++])
            }
        }
        return out.toIntArray()
    }

    class Leaf(val source: IntArray, val offset: Int, override val size: Int) : IntBitSlice() {
        override val height: Int get() = 0
    }

    class Branch(
        val low: IntBitSlice,
        val high: IntBitSlice,
        override val height: Int,
        override val size: Int,
    ) : IntBitSlice()

    companion object {
        // MSB-first [parts] concatenated into an LSB-first slice without copying prefixes.
        fun concatAll(parts: List<IntBitSlice>, step: () -> Unit): IntBitSlice {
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

        private fun buildBalanced(
            parts: List<IntBitSlice>,
            start: Int,
            end: Int,
            step: () -> Unit,
        ): IntBitSlice {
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

internal fun intBitSliceOf(bits: IntArray): IntBitSlice {
    require(bits.isNotEmpty())
    return IntBitSlice.Leaf(bits, 0, bits.size)
}

internal fun IntBitSlice.asIntArrayOrNull(): IntArray? =
    (this as? IntBitSlice.Leaf)?.takeIf { it.offset == 0 && it.size == it.source.size }?.source
