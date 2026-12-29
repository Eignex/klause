package com.eignex.klause.factor.scheduling

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.LongArrayList

// The least accepted value of `domain` among its minimum and the far edges of what is placed already.
internal inline fun earliestFit(
    domain: IntDomain,
    candidates: LongArrayList,
    placedCount: Int,
    farEdge: (Int) -> Long,
    accepts: (Long) -> Boolean,
): Long? {
    candidates.clear()
    candidates.add(domain.min)
    for (p in 0 until placedCount) {
        val edge = farEdge(p)
        if (edge > domain.min && edge <= domain.max) candidates.add(edge)
    }
    var last: Long? = null
    for (position in argsortBy(candidates.size) { a, b -> candidates[a].compareTo(candidates[b]) }) {
        val value = domain.ceilingOrNull(candidates[position]) ?: continue
        if (value == last) continue
        last = value
        if (accepts(value)) return value
    }
    return null
}
