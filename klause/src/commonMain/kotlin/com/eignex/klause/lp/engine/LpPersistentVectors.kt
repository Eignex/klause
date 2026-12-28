package com.eignex.klause.lp.engine

private const val WORD_SHIFT = 6
private const val WORD_BITS = 1 shl WORD_SHIFT
private const val WORD_MASK = WORD_BITS - 1

private val EMPTY_DOUBLES = DoubleArray(0)
private val EMPTY_LONGS = LongArray(0)
private val EMPTY_BOOLEANS = BooleanArray(0)

// Fixed-size persistent 32-ary vector of primitive Doubles sharing `LpPersistentTrail`'s chunk geometry.
// Unchanged chunks are shared across snapshots; bit-identical writes preserve signed zero and allocate nothing.
internal class LpDoubleVector private constructor(
    val size: Int,
    private val rootShift: Int,
    private val root: Any,
) {
    @Suppress("UNCHECKED_CAST")
    operator fun get(index: Int): Double {
        if (index !in 0 until size) throw IndexOutOfBoundsException("index=$index size=$size")
        return when (rootShift) {
            0 -> (root as DoubleArray)[index]
            CHUNK_SHIFT ->
                ((root as Array<Any>)[index ushr CHUNK_SHIFT] as DoubleArray)[index and CHUNK_MASK]

            2 * CHUNK_SHIFT -> (
                ((root as Array<Any>)[index ushr (2 * CHUNK_SHIFT)] as Array<Any>)[
                    (index ushr CHUNK_SHIFT) and CHUNK_MASK,
                ] as DoubleArray
                )[index and CHUNK_MASK]

            else -> getDeep(index)
        }
    }

    @Suppress("UNCHECKED_CAST")
    private fun getDeep(index: Int): Double {
        var node = root
        var shift = rootShift
        while (shift > 0) {
            node = (node as Array<Any>)[(index ushr shift) and CHUNK_MASK]
            shift -= CHUNK_SHIFT
        }
        return (node as DoubleArray)[index and CHUNK_MASK]
    }

    fun with(
        index: Int,
        value: Double,
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit = { _, _ -> },
    ): LpDoubleVector {
        require(index in 0 until size)
        if (get(index).toRawBits() == value.toRawBits()) return this
        val updated = setSingle(root, rootShift, index, value, onReserve)
        return LpDoubleVector(size, rootShift, updated)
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
        for (pos in indices.indices) {
            val index = indices[pos]
            require(index in 0 until size)
            if (pos > 0) require(indices[pos - 1] < index)
        }
        val updated = setRange(root, rootShift, indices, values, 0, indices.size, onReserve)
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
        return forEachNode(root, rootShift, 0, action)
    }

    @Suppress("UNCHECKED_CAST")
    fun toDoubleArray(): DoubleArray {
        if (size == 0) return EMPTY_DOUBLES
        if (rootShift == 0) return (root as DoubleArray).copyOf()
        val out = DoubleArray(size)
        copyInto(root, rootShift, 0, out)
        return out
    }

    @Suppress("UNCHECKED_CAST")
    private fun setSingle(
        node: Any,
        shift: Int,
        index: Int,
        value: Double,
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit,
    ): Any {
        if (shift == 0) {
            val leaf = node as DoubleArray
            onReserve(leaf.size, 0)
            val copied = leaf.copyOf()
            copied[index and CHUNK_MASK] = value
            return copied
        }
        val children = node as Array<Any>
        val slot = (index ushr shift) and CHUNK_MASK
        val newChild = setSingle(children[slot], shift - CHUNK_SHIFT, index, value, onReserve)
        onReserve(0, children.size)
        val copied = children.copyOf()
        copied[slot] = newChild
        return copied
    }

    @Suppress("UNCHECKED_CAST")
    private fun setRange(
        node: Any,
        shift: Int,
        indices: IntArray,
        values: DoubleArray,
        from: Int,
        to: Int,
        onReserve: (leafValues: Int, spineRefs: Int) -> Unit,
    ): Any {
        if (shift == 0) {
            val leaf = node as DoubleArray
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
        val children = node as Array<Any>
        var copied: Array<Any>? = null
        val childShift = shift - CHUNK_SHIFT
        var pos = from
        while (pos < to) {
            val slot = (indices[pos] ushr shift) and CHUNK_MASK
            var end = pos + 1
            while (end < to && ((indices[end] ushr shift) and CHUNK_MASK) == slot) end++
            val oldChild = children[slot]
            val newChild = setRange(oldChild, childShift, indices, values, pos, end, onReserve)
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

    @Suppress("UNCHECKED_CAST")
    private fun forEachNode(node: Any, shift: Int, base: Int, action: (Int, Double) -> Boolean): Boolean {
        if (shift == 0) {
            val leaf = node as DoubleArray
            for (i in leaf.indices) if (!action(base + i, leaf[i])) return false
            return true
        }
        val children = node as Array<Any>
        val childShift = shift - CHUNK_SHIFT
        for (slot in children.indices) {
            if (!forEachNode(children[slot], childShift, base + (slot shl shift), action)) return false
        }
        return true
    }

    @Suppress("UNCHECKED_CAST")
    private fun copyInto(node: Any, shift: Int, base: Int, out: DoubleArray) {
        if (shift == 0) {
            (node as DoubleArray).copyInto(out, destinationOffset = base)
            return
        }
        val children = node as Array<Any>
        val childShift = shift - CHUNK_SHIFT
        for (slot in children.indices) {
            copyInto(children[slot], childShift, base + (slot shl shift), out)
        }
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
    @Suppress("UNCHECKED_CAST")
    operator fun get(index: Int): Boolean {
        if (index !in 0 until size) throw IndexOutOfBoundsException("index=$index size=$size")
        val wordIndex = index ushr WORD_SHIFT
        val word = when (rootShift) {
            0 -> (root as LongArray)[wordIndex]
            CHUNK_SHIFT ->
                ((root as Array<Any>)[wordIndex ushr CHUNK_SHIFT] as LongArray)[wordIndex and CHUNK_MASK]

            2 * CHUNK_SHIFT -> (
                ((root as Array<Any>)[wordIndex ushr (2 * CHUNK_SHIFT)] as Array<Any>)[
                    (wordIndex ushr CHUNK_SHIFT) and CHUNK_MASK,
                ] as LongArray
                )[wordIndex and CHUNK_MASK]

            else -> wordDeep(wordIndex)
        }
        return ((word ushr (index and WORD_MASK)) and 1L) != 0L
    }

    @Suppress("UNCHECKED_CAST")
    private fun wordDeep(wordIndex: Int): Long {
        var node = root
        var shift = rootShift
        while (shift > 0) {
            node = (node as Array<Any>)[(wordIndex ushr shift) and CHUNK_MASK]
            shift -= CHUNK_SHIFT
        }
        return (node as LongArray)[wordIndex and CHUNK_MASK]
    }

    fun with(
        index: Int,
        value: Boolean,
        onReserve: (leafWords: Int, spineRefs: Int) -> Unit = { _, _ -> },
    ): LpBitVector {
        require(index in 0 until size)
        if (get(index) == value) return this
        val updated = setSingle(root, rootShift, index ushr WORD_SHIFT, 1L shl (index and WORD_MASK), value, onReserve)
        return LpBitVector(size, rootShift, updated)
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
        for (pos in indices.indices) {
            val index = indices[pos]
            require(index in 0 until size)
            if (pos > 0) require(indices[pos - 1] < index)
        }
        val updated = setRange(root, rootShift, indices, values, 0, indices.size, onReserve)
        return if (updated === root) this else LpBitVector(size, rootShift, updated)
    }

    fun forEachSetBit(action: (Int) -> Boolean): Boolean {
        if (size == 0) return true
        return forEachSetBitNode(root, rootShift, 0, action)
    }

    fun toBooleanArray(): BooleanArray {
        if (size == 0) return EMPTY_BOOLEANS
        val out = BooleanArray(size)
        copyInto(root, rootShift, 0, out)
        return out
    }

    @Suppress("UNCHECKED_CAST")
    private fun setSingle(
        node: Any,
        shift: Int,
        wordIndex: Int,
        bitMask: Long,
        value: Boolean,
        onReserve: (leafWords: Int, spineRefs: Int) -> Unit,
    ): Any {
        if (shift == 0) {
            val leaf = node as LongArray
            onReserve(leaf.size, 0)
            val copied = leaf.copyOf()
            val slot = wordIndex and CHUNK_MASK
            copied[slot] = if (value) copied[slot] or bitMask else copied[slot] and bitMask.inv()
            return copied
        }
        val children = node as Array<Any>
        val slot = (wordIndex ushr shift) and CHUNK_MASK
        val newChild = setSingle(children[slot], shift - CHUNK_SHIFT, wordIndex, bitMask, value, onReserve)
        onReserve(0, children.size)
        val copied = children.copyOf()
        copied[slot] = newChild
        return copied
    }

    @Suppress("UNCHECKED_CAST")
    private fun setRange(
        node: Any,
        shift: Int,
        indices: IntArray,
        values: BooleanArray,
        from: Int,
        to: Int,
        onReserve: (leafWords: Int, spineRefs: Int) -> Unit,
    ): Any {
        if (shift == 0) {
            val leaf = node as LongArray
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
        val children = node as Array<Any>
        var copied: Array<Any>? = null
        val childShift = shift - CHUNK_SHIFT
        val bitShift = WORD_SHIFT + shift
        var pos = from
        while (pos < to) {
            val slot = (indices[pos] ushr bitShift) and CHUNK_MASK
            var end = pos + 1
            while (end < to && ((indices[end] ushr bitShift) and CHUNK_MASK) == slot) end++
            val oldChild = children[slot]
            val newChild = setRange(oldChild, childShift, indices, values, pos, end, onReserve)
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

    @Suppress("UNCHECKED_CAST")
    private fun forEachSetBitNode(node: Any, shift: Int, baseWord: Int, action: (Int) -> Boolean): Boolean {
        if (shift == 0) {
            val words = node as LongArray
            for (w in words.indices) {
                var bits = words[w]
                if (bits == 0L) continue
                val baseBit = (baseWord + w) shl WORD_SHIFT
                while (bits != 0L) {
                    val tz = bits.countTrailingZeroBits()
                    if (!action(baseBit + tz)) return false
                    bits = bits and (bits - 1L)
                }
            }
            return true
        }
        val children = node as Array<Any>
        val childShift = shift - CHUNK_SHIFT
        for (slot in children.indices) {
            if (!forEachSetBitNode(children[slot], childShift, baseWord + (slot shl shift), action)) return false
        }
        return true
    }

    @Suppress("UNCHECKED_CAST")
    private fun copyInto(node: Any, shift: Int, baseWord: Int, out: BooleanArray) {
        if (shift == 0) {
            val words = node as LongArray
            for (w in words.indices) {
                var bits = words[w]
                if (bits == 0L) continue
                val baseBit = (baseWord + w) shl WORD_SHIFT
                while (bits != 0L) {
                    val tz = bits.countTrailingZeroBits()
                    out[baseBit + tz] = true
                    bits = bits and (bits - 1L)
                }
            }
            return
        }
        val children = node as Array<Any>
        val childShift = shift - CHUNK_SHIFT
        for (slot in children.indices) {
            copyInto(children[slot], childShift, baseWord + (slot shl shift), out)
        }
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
