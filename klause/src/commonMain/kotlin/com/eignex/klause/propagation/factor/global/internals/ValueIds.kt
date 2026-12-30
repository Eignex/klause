package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.factor.global.internals.REGIN_COMPACT_VALUE_RANGE
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

// Dense ids for values, in the order they are first seen. Narrow root ranges use a flat array lookup to
// avoid hash probing on every edge of dense-hole domains.
internal class ValueIds {
    private val ids = MutableLongIntMap()
    val valueOfId = LongArrayList()
    private var compactOrigin = 0L
    private var compact = emptyIntArray()

    fun initCompact(origin: Long, max: Long) {
        if (compact.isNotEmpty() || valueOfId.size > 0) return
        val extent = max - origin
        if (extent in 0L until REGIN_COMPACT_VALUE_RANGE.toLong()) {
            compactOrigin = origin
            compact = IntArray(extent.toInt() + 1) { -1 }
        }
    }

    fun find(value: Long): Int {
        val arr = compact
        if (arr.isNotEmpty()) {
            val offset = value - compactOrigin
            if (offset in 0L until arr.size.toLong()) return arr[offset.toInt()]
        }
        return ids.getOrDefault(value, -1)
    }

    fun idFor(value: Long): Int {
        val arr = compact
        if (arr.isNotEmpty()) {
            val offset = value - compactOrigin
            if (offset in 0L until arr.size.toLong()) {
                val idx = offset.toInt()
                val existing = arr[idx]
                if (existing >= 0) return existing
                val id = valueOfId.size
                valueOfId.add(value)
                arr[idx] = id
                return id
            }
        }
        var id = ids.getOrDefault(value, -1)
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
