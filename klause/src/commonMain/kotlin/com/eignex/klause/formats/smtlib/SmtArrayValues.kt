package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.IdentityKey

internal fun smtArrayEntries(entries: ArrayList<Pair<SmtValue, SmtValue>>): List<Pair<SmtValue, SmtValue>> =
    SharedArrayEntries.adopt(entries)

internal fun smtArrayStore(base: SmtValue.Array, index: SmtValue, value: SmtValue): SmtValue.Array =
    base.copy(entries = SharedArrayEntries.wrap(base.entries).append(index to value))

internal fun smtArraySelect(array: SmtValue.Array, index: SmtValue, values: SmtModelValues): SmtValue? {
    forEachEntryReversed(array.entries) { key, value ->
        values.checkpoint()
        if (index === key) return value
        when (values.equal(index, key)) {
            true -> return value
            false -> Unit
            null -> return null
        }
    }
    return array.default
}

internal fun smtArraysEqual(left: SmtValue.Array, right: SmtValue.Array, values: SmtModelValues): Boolean? {
    values.checkpoint()
    if (left === right) return true
    if (left.sort != right.sort) return false
    if (left.default === right.default) {
        val common = SharedArrayEntries.commonPrefixLength(left.entries, right.entries, values)
        return smtSharedPrefixArraysEqual(left, right, common, values)
    }
    val leftKeys = KeyedArray.of(left, values)
    val rightKeys = if (leftKeys == null) null else KeyedArray.of(right, values)
    if (leftKeys != null && rightKeys != null) {
        val keys = leftKeys.elements.keys union rightKeys.elements.keys
        for (index in keys) {
            values.checkpoint()
            if (leftKeys[index] != rightKeys[index]) return false
        }
        return smtDefaultsEqual(left, right, keys.size, false, values)
    }
    val indexes = ArrayList<SmtValue>()
    var unavailable = false
    fun checkIndex(index: SmtValue): Boolean {
        values.checkpoint()
        val a = smtArraySelect(left, index, values)
        val b = smtArraySelect(right, index, values)
        when (if (a == null || b == null) null else values.equal(a, b)) {
            false -> return false
            null -> unavailable = true
            true -> Unit
        }
        var present = false
        for (previous in indexes) {
            values.checkpoint()
            when (values.equal(previous, index)) {
                true -> {
                    present = true
                    break
                }
                false -> Unit
                null -> unavailable = true
            }
        }
        if (!present) indexes += index
        return true
    }
    forEachEntryForward(left.entries) { index, _ ->
        if (!checkIndex(index)) return false
    }
    forEachEntryForward(right.entries) { index, _ ->
        if (!checkIndex(index)) return false
    }
    return smtDefaultsEqual(left, right, indexes.size, unavailable, values)
}

// Two arrays sharing [default] and the first [common] updates agree everywhere outside their suffixes.
private fun smtSharedPrefixArraysEqual(
    left: SmtValue.Array,
    right: SmtValue.Array,
    common: Int,
    values: SmtModelValues,
): Boolean? {
    val leftSuffix = left.entries.size - common
    val rightSuffix = right.entries.size - common
    if (leftSuffix == 0 && rightSuffix == 0) return true
    if (leftSuffix == 1 && rightSuffix == 1) {
        val (lk, lv) = lastEntryOf(left.entries)
        val (rk, rv) = lastEntryOf(right.entries)
        val sameKey = if (lk === rk) true else values.equal(lk, rk)
        if (sameKey == true) return if (lv === rv) true else values.equal(lv, rv)
    }
    smtKeyedSharedPrefixEqual(left, right, common, values)?.let { return it }
    var unavailable = false
    val checked = HashSet<IdentityKey>(leftSuffix + rightSuffix)
    fun checkIndex(index: SmtValue): Boolean {
        if (!checked.add(IdentityKey(index))) return true
        values.checkpoint()
        val a = smtArraySelect(left, index, values)
        val b = smtArraySelect(right, index, values)
        when (if (a == null || b == null) null else values.equal(a, b)) {
            false -> return false
            null -> unavailable = true
            true -> Unit
        }
        return true
    }
    forEachEntryAfter(left.entries, common) { index, _ ->
        if (!checkIndex(index)) return false
    }
    forEachEntryAfter(right.entries, common) { index, _ ->
        if (!checkIndex(index)) return false
    }
    return if (unavailable) null else true
}

// Compares keyed suffixes first and scans the shared prefix in reverse only for one-sided suffix keys.
private fun smtKeyedSharedPrefixEqual(
    left: SmtValue.Array,
    right: SmtValue.Array,
    common: Int,
    values: SmtModelValues,
): Boolean? {
    val leftSuffix = HashMap<Any, Any>()
    forEachEntryAfter(left.entries, common) { index, element ->
        values.checkpoint()
        val k = values.equalityKey(index) ?: return null
        val v = values.equalityKey(element) ?: return null
        leftSuffix[k] = v
    }
    val rightSuffix = HashMap<Any, Any>()
    forEachEntryAfter(right.entries, common) { index, element ->
        values.checkpoint()
        val k = values.equalityKey(index) ?: return null
        val v = values.equalityKey(element) ?: return null
        rightSuffix[k] = v
    }
    val needPrefix = HashMap<Any, Any>()
    for ((k, lv) in leftSuffix) {
        values.checkpoint()
        val rv = rightSuffix[k]
        if (rv != null) {
            if (lv != rv) return false
        } else {
            needPrefix[k] = lv
        }
    }
    for ((k, rv) in rightSuffix) {
        values.checkpoint()
        if (k !in leftSuffix) needPrefix[k] = rv
    }
    if (needPrefix.isEmpty()) return true
    forEachEntryReversedPrefix(left.entries, common) { index, element ->
        values.checkpoint()
        val pk = values.equalityKey(index) ?: return null
        val expected = needPrefix.remove(pk) ?: return@forEachEntryReversedPrefix
        val pv = values.equalityKey(element) ?: return null
        if (pv != expected) return false
        if (needPrefix.isEmpty()) return true
    }
    if (needPrefix.isEmpty()) return true
    val defaultKey = values.equalityKey(left.default) ?: return null
    for (expected in needPrefix.values) {
        values.checkpoint()
        if (expected != defaultKey) return false
    }
    return true
}

// Equality of two arrays that agree on [indexes] distinct indexes, where [unavailable] marks an undecided comparison.
private fun smtDefaultsEqual(
    left: SmtValue.Array,
    right: SmtValue.Array,
    indexes: Int,
    unavailable: Boolean,
    values: SmtModelValues,
): Boolean? {
    val covered = arrayIndexCardinality(left.sort.index, indexes + 1, values)?.let { it <= indexes } == true
    if (covered) return if (unavailable) null else true
    return when (values.equal(left.default, right.default)) {
        true -> if (unavailable) null else true
        false -> if (unavailable || arrayIndexCardinality(left.sort.index, indexes + 1, values) == null) null
        else false
        null -> null
    }
}

// An array by the equality keys of its indexes and elements, so that a comparison looks each index up once.
private class KeyedArray(val elements: Map<Any, Any>, private val default: Any) {
    operator fun get(index: Any): Any = elements[index] ?: default

    companion object {
        fun of(array: SmtValue.Array, values: SmtModelValues): KeyedArray? {
            val default = values.equalityKey(array.default) ?: return null
            val elements = HashMap<Any, Any>()
            forEachEntryForward(array.entries) { index, element ->
                values.checkpoint()
                elements[values.equalityKey(index) ?: return null] = values.equalityKey(element) ?: return null
            }
            return KeyedArray(elements, default)
        }
    }
}

// Persistent versioned update list for reconstructed arrays. Extending the tip of a chain appends in
// place; branching allocates a child segment over the shared prefix so store chains take linear space.
internal class SharedArrayEntries private constructor(
    private val prefix: SharedArrayEntries?,
    private val jump: SharedArrayEntries?,
    private val storage: List<Pair<SmtValue, SmtValue>>,
    private val localSize: Int,
    private val mutableStorage: ArrayList<Pair<SmtValue, SmtValue>>?,
) : AbstractList<Pair<SmtValue, SmtValue>>() {
    private val prefixSize: Int = prefix?.size ?: 0
    private val segmentDepth: Int = if (prefix == null) 0 else prefix.segmentDepth + 1
    override val size: Int = prefixSize + localSize

    override fun get(index: Int): Pair<SmtValue, SmtValue> {
        if (index !in 0 until size) throw IndexOutOfBoundsException("index $index of $size entries")
        var node = this
        while (index < node.prefixSize) {
            val target = node.jump
            node = if (target != null && index < target.size) target else node.prefix ?: break
        }
        return node.storage[index - node.prefixSize]
    }

    fun append(entry: Pair<SmtValue, SmtValue>): SharedArrayEntries {
        if (mutableStorage != null && mutableStorage.size == localSize) {
            mutableStorage.add(entry)
            return SharedArrayEntries(prefix, jump, storage, localSize + 1, mutableStorage)
        }
        val child = ArrayList<Pair<SmtValue, SmtValue>>(4)
        child.add(entry)
        return SharedArrayEntries(this, computeJump(this), child, 1, child)
    }

    fun lastEntry(): Pair<SmtValue, SmtValue> = storage[localSize - 1]

    inline fun forEachReversed(action: (SmtValue, SmtValue) -> Unit) {
        var node: SharedArrayEntries? = this
        while (node != null) {
            val list = node.storage
            for (i in node.localSize - 1 downTo 0) {
                val entry = list[i]
                action(entry.first, entry.second)
            }
            node = node.prefix
        }
    }

    inline fun forEachReversedPrefix(endExclusive: Int, action: (SmtValue, SmtValue) -> Unit) {
        if (endExclusive <= 0) return
        var node: SharedArrayEntries? = this
        while (node != null && node.prefixSize >= endExclusive) {
            val target = node.jump
            node = if (target != null && endExclusive <= target.size) target else node.prefix
        }
        while (node != null) {
            val list = node.storage
            val high = minOf(node.localSize, endExclusive - node.prefixSize)
            for (i in high - 1 downTo 0) {
                val entry = list[i]
                action(entry.first, entry.second)
            }
            node = node.prefix
        }
    }

    inline fun forEachForwardAfter(startIndex: Int, action: (SmtValue, SmtValue) -> Unit) {
        if (startIndex >= size) return
        if (prefix == null || startIndex >= prefixSize) {
            val list = storage
            val low = maxOf(0, startIndex - prefixSize)
            for (i in low until localSize) {
                val entry = list[i]
                action(entry.first, entry.second)
            }
            return
        }
        val segments = ArrayList<SharedArrayEntries>()
        var node: SharedArrayEntries? = this
        while (node != null && node.size > startIndex) {
            segments.add(node)
            node = node.prefix
        }
        for (s in segments.lastIndex downTo 0) {
            val seg = segments[s]
            val list = seg.storage
            val low = maxOf(0, startIndex - seg.prefixSize)
            for (i in low until seg.localSize) {
                val entry = list[i]
                action(entry.first, entry.second)
            }
        }
    }

    companion object {
        fun adopt(entries: ArrayList<Pair<SmtValue, SmtValue>>): SharedArrayEntries =
            SharedArrayEntries(null, null, entries, entries.size, entries)

        fun wrap(entries: List<Pair<SmtValue, SmtValue>>): SharedArrayEntries =
            entries as? SharedArrayEntries ?: SharedArrayEntries(null, null, entries, entries.size, null)

        private fun computeJump(parent: SharedArrayEntries): SharedArrayEntries {
            val first = parent.jump ?: return parent
            val second = first.jump ?: return parent
            return if (parent.segmentDepth - first.segmentDepth == first.segmentDepth - second.segmentDepth) {
                second
            } else {
                parent
            }
        }

        fun commonPrefixLength(
            left: List<Pair<SmtValue, SmtValue>>,
            right: List<Pair<SmtValue, SmtValue>>,
            values: SmtModelValues,
        ): Int {
            if (left === right) return left.size
            val leftShared = left as? SharedArrayEntries
            val rightShared = right as? SharedArrayEntries
            if (leftShared != null && rightShared != null) {
                return sharedCommonPrefixLength(leftShared, rightShared, values)
            }
            if (leftShared != null) return rootPrefixLength(leftShared, right, values)
            if (rightShared != null) return rootPrefixLength(rightShared, left, values)
            return 0
        }

        private fun rootPrefixLength(
            shared: SharedArrayEntries,
            plain: List<Pair<SmtValue, SmtValue>>,
            values: SmtModelValues,
        ): Int {
            var node: SharedArrayEntries? = shared
            while (node != null) {
                values.checkpoint()
                if (node.prefix == null) {
                    return if (node.storage === plain) minOf(node.size, plain.size) else 0
                }
                node = node.jump ?: node.prefix
            }
            return 0
        }

        private fun sharedCommonPrefixLength(
            left: SharedArrayEntries,
            right: SharedArrayEntries,
            values: SmtModelValues,
        ): Int {
            var a = left
            var b = right
            if (a.storage === b.storage) return a.prefixSize + minOf(a.localSize, b.localSize)
            while (a.segmentDepth > b.segmentDepth) {
                values.checkpoint()
                val next = a.jump
                a = (if (next != null && next.segmentDepth >= b.segmentDepth) next else a.prefix) ?: return 0
            }
            while (b.segmentDepth > a.segmentDepth) {
                values.checkpoint()
                val next = b.jump
                b = (if (next != null && next.segmentDepth >= a.segmentDepth) next else b.prefix) ?: return 0
            }
            while (true) {
                values.checkpoint()
                if (a.storage === b.storage) return a.prefixSize + minOf(a.localSize, b.localSize)
                a = a.prefix ?: return 0
                b = b.prefix ?: return 0
            }
        }
    }
}

private fun lastEntryOf(entries: List<Pair<SmtValue, SmtValue>>): Pair<SmtValue, SmtValue> =
    if (entries is SharedArrayEntries) entries.lastEntry() else entries[entries.lastIndex]

private inline fun forEachEntryReversed(
    entries: List<Pair<SmtValue, SmtValue>>,
    action: (SmtValue, SmtValue) -> Unit,
) {
    if (entries is SharedArrayEntries) {
        entries.forEachReversed(action)
    } else {
        for (i in entries.lastIndex downTo 0) {
            val entry = entries[i]
            action(entry.first, entry.second)
        }
    }
}

private inline fun forEachEntryForward(
    entries: List<Pair<SmtValue, SmtValue>>,
    action: (SmtValue, SmtValue) -> Unit,
) {
    if (entries is SharedArrayEntries) {
        entries.forEachForwardAfter(0, action)
    } else {
        for (entry in entries) action(entry.first, entry.second)
    }
}

private inline fun forEachEntryAfter(
    entries: List<Pair<SmtValue, SmtValue>>,
    startIndex: Int,
    action: (SmtValue, SmtValue) -> Unit,
) {
    if (entries is SharedArrayEntries) {
        entries.forEachForwardAfter(startIndex, action)
    } else {
        for (i in startIndex until entries.size) {
            val entry = entries[i]
            action(entry.first, entry.second)
        }
    }
}

private inline fun forEachEntryReversedPrefix(
    entries: List<Pair<SmtValue, SmtValue>>,
    endExclusive: Int,
    action: (SmtValue, SmtValue) -> Unit,
) {
    if (entries is SharedArrayEntries) {
        entries.forEachReversedPrefix(endExclusive, action)
    } else {
        for (i in endExclusive - 1 downTo 0) {
            val entry = entries[i]
            action(entry.first, entry.second)
        }
    }
}

private fun arrayIndexCardinality(sort: SmtSort, cap: Int, values: SmtModelValues): Int? {
    values.checkpoint()
    return when (sort) {
        SmtSort.Bool -> minOf(2, cap)
        SmtSort.Int, SmtSort.Real -> cap
        is SmtSort.BitVector -> if (sort.width >= 31) cap else minOf(1 shl sort.width, cap)
        is SmtSort.Uninterpreted -> (values as? SmtSortCardinalities)?.cardinality(sort, cap)
        is SmtSort.Array -> {
            val element = arrayIndexCardinality(sort.element, cap, values) ?: return null
            if (element == 1) return 1
            val count = arrayIndexCardinality(sort.index, cap, values) ?: return null
            var result = 1L
            repeat(count) {
                values.checkpoint()
                result *= element
                if (result >= cap) return cap
            }
            result.toInt()
        }
    }
}
