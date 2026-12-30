package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

// Dense ids for values, in the order they are first seen.
internal class ValueIds {
    private val ids = MutableLongIntMap()
    val valueOfId = LongArrayList()

    fun find(value: Long): Int = ids.getOrDefault(value, -1)

    fun idFor(value: Long): Int {
        var id = find(value)
        if (id < 0) {
            id = valueOfId.size
            valueOfId.add(value)
            ids.put(value, id)
        }
        return id
    }

    // The ids of the values of `domain` in ascending value order, written over `reuse` when the size matches. `step`
    // runs before each value.
    inline fun idsOf(domain: IntDomain, reuse: IntArray = emptyIntArray(), step: () -> Unit = {}): IntArray {
        val span = domain.values
        val row = if (reuse.size == span.size) reuse else IntArray(span.size)
        var index = 0
        span.forEachValue {
            step()
            row[index++] = idFor(it)
        }
        return row
    }
}
