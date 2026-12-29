package com.eignex.klause.lp.engine

private const val WORD_SHIFT = 6
private const val WORD_BITS = 1 shl WORD_SHIFT
private const val WORD_MASK = WORD_BITS - 1

private val EMPTY_DOUBLES = DoubleArray(0)
private val EMPTY_LONGS = LongArray(0)
private val EMPTY_BOOLEANS = BooleanArray(0)

// The leaf chunk covering `index`, at a fixed depth for up to three levels.
@Suppress("UNCHECKED_CAST", "NOTHING_TO_INLINE")
private inline fun leafAt(root: Any, rootShift: Int, index: Int): Any = when (rootShift) {
    0 -> root
    CHUNK_SHIFT -> (root as Array<Any>)[index ushr CHUNK_SHIFT]
    2 * CHUNK_SHIFT ->
        ((root as Array<Any>)[index ushr (2 * CHUNK_SHIFT)] as Array<Any>)[(index ushr CHUNK_SHIFT) and CHUNK_MASK]

    else -> deepLeafAt(root, rootShift, index)
}

@Suppress("UNCHECKED_CAST")
private fun deepLeafAt(root: Any, rootShift: Int, index: Int): Any {
    var node = root
    var shift = rootShift
    while (shift > 0) {
        node = (node as Array<Any>)[(index ushr shift) and CHUNK_MASK]
        shift -= CHUNK_SHIFT
    }
    return node
}

// Copies the path from `node` to the leaf covering `index`, which `leaf` replaces.
@Suppress("UNCHECKED_CAST")
private fun replaceLeaf(
    node: Any,
    shift: Int,
    index: Int,
    leaf: Any,
    onReserve: (leafEntries: Int, spineRefs: Int) -> Unit,
): Any {
    if (shift == 0) return leaf
    val children = node as Array<Any>
    val slot = (index ushr shift) and CHUNK_MASK
    val newChild = replaceLeaf(children[slot], shift - CHUNK_SHIFT, index, leaf, onReserve)
    onReserve(0, children.size)
    val copied = children.copyOf()
    copied[slot] = newChild
    return copied
}

private fun requireAscending(indices: IntArray, size: Int) {
    for (pos in indices.indices) {
        val index = indices[pos]
        require(index in 0 until size)
        if (pos > 0) require(indices[pos - 1] < index)
    }
}

// Rewrites the leaves covering the ascending `indices[from until to]`, copying each touched node once. A leaf entry
// covers `1 shl entryShift` indices, and `updateLeaf` returns its argument when the leaf keeps its content.
@Suppress("UNCHECKED_CAST")
private fun updateLeaves(
    node: Any,
    shift: Int,
    entryShift: Int,
    indices: IntArray,
    from: Int,
    to: Int,
    onReserve: (leafEntries: Int, spineRefs: Int) -> Unit,
    updateLeaf: (leaf: Any, from: Int, to: Int) -> Any,
): Any {
    if (shift == 0) return updateLeaf(node, from, to)
    val children = node as Array<Any>
    var copied: Array<Any>? = null
    val indexShift = entryShift + shift
    var pos = from
    while (pos < to) {
        val slot = (indices[pos] ushr indexShift) and CHUNK_MASK
        var end = pos + 1
        while (end < to && ((indices[end] ushr indexShift) and CHUNK_MASK) == slot) end++
        val oldChild = children[slot]
        val newChild =
            updateLeaves(oldChild, shift - CHUNK_SHIFT, entryShift, indices, pos, end, onReserve, updateLeaf)
        if (newChild !== oldChild) {
            val target = copied ?: run {
                onReserve(0, children.size)
                children.copyOf().also { copied = it }
            }
            target[slot] = newChild
        }
        pos = end
    }
    return copied ?: children
}

// Visits every leaf with the position of its first entry until `action` returns false.
@Suppress("UNCHECKED_CAST")
private fun forEachLeaf(node: Any, shift: Int, base: Int, action: (leaf: Any, base: Int) -> Boolean): Boolean {
    if (shift == 0) return action(node, base)
    val children = node as Array<Any>
    for (slot in children.indices) {
        if (!forEachLeaf(children[slot], shift - CHUNK_SHIFT, base + (slot shl shift), action)) return false
    }
    return true
}

// Fixed-size persistent 32-ary vector of primitive Doubles sharing `LpPersistentTrail`'s chunk geometry.
// Unchanged chunks are shared across snapshots; bit-identical writes preserve signed zero and allocate nothing.
internal class LpDoubleVector private constructor(
    val size: Int,
    private val rootShift: Int,
    private val root: Any,
) {
    operator fun get(index: Int): Double {
        if (index !in 0 until size) throw IndexOutOfBoundsException("index=$index size=$size")
        return (leafAt(root, rootShift, index) as DoubleArray)[index and CHUNK_MASK]
    }

    fun with(
        index: Int,
        value: Double,
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit = { _, _ -> },
    ): LpDoubleVector {
        require(index in 0 until size)
        val leaf = leafAt(root, rootShift, index) as DoubleArray
        val slot = index and CHUNK_MASK
        if (leaf[slot].toRawBits() == value.toRawBits()) return this
        onReserve(leaf.size, 0)
        val copied = leaf.copyOf()
        copied[slot] = value
        return LpDoubleVector(size, rootShift, replaceLeaf(root, rootShift, index, copied, onReserve))
    }

    // Applies updates for strictly ascending distinct indices in one pass, copying each touched chunk at most once.
    fun withSorted(
        indices: IntArray,
        values: DoubleArray,
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit = { _, _ -> },
    ): LpDoubleVector {
        require(indices.size == values.size)
        if (indices.isEmpty()) return this
        if (indices.size == 1) return with(indices[0], values[0], onReserve)
        requireAscending(indices, size)
        val updated = updateLeaves(root, rootShift, 0, indices, 0, indices.size, onReserve) { node, from, to ->
            updatedLeaf(node as DoubleArray, indices, values, from, to, onReserve)
        }
        return if (updated === root) this else LpDoubleVector(size, rootShift, updated)
    }

    fun mapChanged(
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit = { _, _ -> },
        valueAt: (Int) -> Double,
    ): LpDoubleVector {
        if (size == 0) return this
        val updated = mapNode(root, rootShift, 0, rejectNaN = false, onReserve, valueAt) ?: return this
        return if (updated === root) this else LpDoubleVector(size, rootShift, updated)
    }

    fun mapChangedOrNull(
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit = { _, _ -> },
        valueAt: (Int) -> Double,
    ): LpDoubleVector? {
        if (size == 0) return this
        val updated = mapNode(root, rootShift, 0, rejectNaN = true, onReserve, valueAt) ?: return null
        return if (updated === root) this else LpDoubleVector(size, rootShift, updated)
    }

    fun forEachIndexed(action: (index: Int, value: Double) -> Boolean): Boolean {
        if (size == 0) return true
        return forEachLeaf(root, rootShift, 0) { node, base ->
            val leaf = node as DoubleArray
            for (i in leaf.indices) if (!action(base + i, leaf[i])) return@forEachLeaf false
            true
        }
    }

    fun toDoubleArray(): DoubleArray {
        if (size == 0) return EMPTY_DOUBLES
        if (rootShift == 0) return (root as DoubleArray).copyOf()
        val out = DoubleArray(size)
        forEachLeaf(root, rootShift, 0) { node, base ->
            (node as DoubleArray).copyInto(out, destinationOffset = base)
            true
        }
        return out
    }

    private fun updatedLeaf(
        leaf: DoubleArray,
        indices: IntArray,
        values: DoubleArray,
        from: Int,
        to: Int,
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit,
    ): DoubleArray {
        var changed = false
        for (pos in from until to) {
            val slot = indices[pos] and CHUNK_MASK
            if (leaf[slot].toRawBits() != values[pos].toRawBits()) {
                changed = true
                break
            }
        }
        if (!changed) return leaf
        onReserve(leaf.size, 0)
        val copied = leaf.copyOf()
        for (pos in from until to) copied[indices[pos] and CHUNK_MASK] = values[pos]
        return copied
    }

    @Suppress("UNCHECKED_CAST")
    private fun mapNode(
        node: Any,
        shift: Int,
        base: Int,
        rejectNaN: Boolean,
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit,
        valueAt: (Int) -> Double,
    ): Any? {
        if (shift == 0) {
            val leaf = node as DoubleArray
            var copied: DoubleArray? = null
            for (i in leaf.indices) {
                val value = valueAt(base + i)
                if (rejectNaN && value.isNaN()) return null
                val target = copied
                if (target != null) {
                    target[i] = value
                } else if (leaf[i].toRawBits() != value.toRawBits()) {
                    onReserve(leaf.size, 0)
                    val next = DoubleArray(leaf.size)
                    leaf.copyInto(next, endIndex = i)
                    next[i] = value
                    copied = next
                }
            }
            return copied ?: leaf
        }
        val children = node as Array<Any>
        var copied: Array<Any>? = null
        val childShift = shift - CHUNK_SHIFT
        for (slot in children.indices) {
            val oldChild = children[slot]
            val newChild = mapNode(oldChild, childShift, base + (slot shl shift), rejectNaN, onReserve, valueAt)
                ?: return null
            if (newChild !== oldChild) {
                val target = copied ?: run {
                    onReserve(0, children.size)
                    children.copyOf().also { copied = it }
                }
                target[slot] = newChild
            }
        }
        return copied ?: children
    }

    companion object {
        val EMPTY: LpDoubleVector = LpDoubleVector(0, 0, EMPTY_DOUBLES)

        fun build(size: Int, valueAt: (Int) -> Double): LpDoubleVector {
            require(size >= 0)
            if (size == 0) return EMPTY
            val shift = rootShiftFor(size)
            return LpDoubleVector(size, shift, buildNode(size, shift, 0, valueAt))
        }

        fun buildOrNull(size: Int, valueAt: (Int) -> Double): LpDoubleVector? {
            require(size >= 0)
            if (size == 0) return EMPTY
            val shift = rootShiftFor(size)
            val built = buildNodeOrNull(size, shift, 0, valueAt) ?: return null
            return LpDoubleVector(size, shift, built)
        }

        // Takes ownership of `values` when it fits in a single leaf.
        fun fromOwned(values: DoubleArray): LpDoubleVector {
            if (values.isEmpty()) return EMPTY
            if (values.size <= CHUNK_SIZE) return LpDoubleVector(values.size, 0, values)
            return build(values.size) { values[it] }
        }

        // Upper bound on leaf Double entries copied across `updates` distinct column edits.
        fun updateCopyWorkBound(size: Int, updates: Int): Long {
            if (size <= 0 || updates <= 0) return 0L
            return minOf(size.toLong(), updates.toLong() * CHUNK_SIZE)
        }

        private fun buildNode(size: Int, shift: Int, base: Int, valueAt: (Int) -> Double): Any {
            val len = nodeLength(size, base, shift)
            if (shift == 0) return DoubleArray(len) { valueAt(base + it) }
            val childShift = shift - CHUNK_SHIFT
            return Array(len) { slot -> buildNode(size, childShift, base + (slot shl shift), valueAt) }
        }

        private fun buildNodeOrNull(size: Int, shift: Int, base: Int, valueAt: (Int) -> Double): Any? {
            val len = nodeLength(size, base, shift)
            if (shift == 0) {
                val leaf = DoubleArray(len)
                for (i in 0 until len) {
                    val value = valueAt(base + i)
                    if (value.isNaN()) return null
                    leaf[i] = value
                }
                return leaf
            }
            val childShift = shift - CHUNK_SHIFT
            val children = arrayOfNulls<Any>(len)
            for (slot in 0 until len) {
                children[slot] = buildNodeOrNull(size, childShift, base + (slot shl shift), valueAt) ?: return null
            }
            @Suppress("UNCHECKED_CAST")
            return children as Array<Any>
        }
    }
}

// Fixed-size persistent 32-ary bit vector packed 64 bits per Long (2048 bits per leaf chunk).
internal class LpBitVector private constructor(
    val size: Int,
    private val rootShift: Int,
    private val root: Any,
) {
    operator fun get(index: Int): Boolean {
        if (index !in 0 until size) throw IndexOutOfBoundsException("index=$index size=$size")
        val wordIndex = index ushr WORD_SHIFT
        val word = (leafAt(root, rootShift, wordIndex) as LongArray)[wordIndex and CHUNK_MASK]
        return ((word ushr (index and WORD_MASK)) and 1L) != 0L
    }

    fun with(
        index: Int,
        value: Boolean,
        onReserve: (leafWords: Int, spineRefs: Int) -> Unit = { _, _ -> },
    ): LpBitVector {
        require(index in 0 until size)
        if (get(index) == value) return this
        val wordIndex = index ushr WORD_SHIFT
        val leaf = leafAt(root, rootShift, wordIndex) as LongArray
        onReserve(leaf.size, 0)
        val copied = leaf.copyOf()
        val slot = wordIndex and CHUNK_MASK
        copied[slot] = copied[slot] xor (1L shl (index and WORD_MASK))
        return LpBitVector(size, rootShift, replaceLeaf(root, rootShift, wordIndex, copied, onReserve))
    }

    // Applies updates for strictly ascending distinct indices in one pass, copying each touched chunk at most once.
    fun withSorted(
        indices: IntArray,
        values: BooleanArray,
        onReserve: (leafWords: Int, spineRefs: Int) -> Unit = { _, _ -> },
    ): LpBitVector {
        require(indices.size == values.size)
        if (indices.isEmpty()) return this
        if (indices.size == 1) return with(indices[0], values[0], onReserve)
        requireAscending(indices, size)
        val updated =
            updateLeaves(root, rootShift, WORD_SHIFT, indices, 0, indices.size, onReserve) { node, from, to ->
                updatedLeaf(node as LongArray, indices, values, from, to, onReserve)
            }
        return if (updated === root) this else LpBitVector(size, rootShift, updated)
    }

    fun forEachSetBit(action: (Int) -> Boolean): Boolean {
        if (size == 0) return true
        return forEachLeaf(root, rootShift, 0) { node, baseWord ->
            val words = node as LongArray
            for (w in words.indices) {
                var bits = words[w]
                val baseBit = (baseWord + w) shl WORD_SHIFT
                while (bits != 0L) {
                    if (!action(baseBit + bits.countTrailingZeroBits())) return@forEachLeaf false
                    bits = bits and (bits - 1L)
                }
            }
            true
        }
    }

    fun toBooleanArray(): BooleanArray {
        if (size == 0) return EMPTY_BOOLEANS
        val out = BooleanArray(size)
        forEachSetBit { bit ->
            out[bit] = true
            true
        }
        return out
    }

    private fun updatedLeaf(
        leaf: LongArray,
        indices: IntArray,
        values: BooleanArray,
        from: Int,
        to: Int,
        onReserve: (leafWords: Int, spineRefs: Int) -> Unit,
    ): LongArray {
        var changed = false
        for (pos in from until to) {
            val index = indices[pos]
            val slot = (index ushr WORD_SHIFT) and CHUNK_MASK
            val current = ((leaf[slot] ushr (index and WORD_MASK)) and 1L) != 0L
            if (current != values[pos]) {
                changed = true
                break
            }
        }
        if (!changed) return leaf
        onReserve(leaf.size, 0)
        val copied = leaf.copyOf()
        for (pos in from until to) {
            val index = indices[pos]
            val slot = (index ushr WORD_SHIFT) and CHUNK_MASK
            val mask = 1L shl (index and WORD_MASK)
            copied[slot] = if (values[pos]) copied[slot] or mask else copied[slot] and mask.inv()
        }
        return copied
    }

    companion object {
        val EMPTY: LpBitVector = LpBitVector(0, 0, EMPTY_LONGS)

        fun build(size: Int, valueAt: (Int) -> Boolean): LpBitVector {
            require(size >= 0)
            if (size == 0) return EMPTY
            val wordCount = ((size - 1) ushr WORD_SHIFT) + 1
            val shift = rootShiftFor(wordCount)
            return LpBitVector(size, shift, buildNode(size, wordCount, shift, 0, valueAt))
        }

        fun of(values: BooleanArray): LpBitVector = build(values.size) { values[it] }

        private fun buildNode(
            size: Int,
            wordCount: Int,
            shift: Int,
            baseWord: Int,
            valueAt: (Int) -> Boolean,
        ): Any {
            val len = nodeLength(wordCount, baseWord, shift)
            if (shift == 0) {
                val leaf = LongArray(len)
                for (w in 0 until len) {
                    val baseBit = (baseWord + w) shl WORD_SHIFT
                    val limit = minOf(WORD_BITS, size - baseBit)
                    var word = 0L
                    for (bit in 0 until limit) {
                        if (valueAt(baseBit + bit)) word = word or (1L shl bit)
                    }
                    leaf[w] = word
                }
                return leaf
            }
            val childShift = shift - CHUNK_SHIFT
            return Array(len) { slot -> buildNode(size, wordCount, childShift, baseWord + (slot shl shift), valueAt) }
        }
    }
}
