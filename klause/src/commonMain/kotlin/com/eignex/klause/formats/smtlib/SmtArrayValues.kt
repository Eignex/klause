package com.eignex.klause.formats.smtlib

internal fun smtArraySelect(array: SmtValue.Array, index: SmtValue, values: SmtModelValues): SmtValue? {
    for ((key, value) in array.entries.asReversed()) {
        values.checkpoint()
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
    if (left.sort != right.sort) return false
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
    for ((index, _) in left.entries + right.entries) {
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
    }
    return smtDefaultsEqual(left, right, indexes.size, unavailable, values)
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
            for ((index, element) in array.entries) {
                values.checkpoint()
                elements[values.equalityKey(index) ?: return null] = values.equalityKey(element) ?: return null
            }
            return KeyedArray(elements, default)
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
