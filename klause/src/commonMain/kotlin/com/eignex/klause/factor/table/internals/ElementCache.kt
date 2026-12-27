package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap

// Domain refs and per-cell array positions for the variable-array Element unchanged/dead-cell fast path.
internal class ElementCache(
    val cachedDoms: Array<IntDomain?>,
    val posOf: IntIntMap,
    val cellFirstPos: IntIntMap,
    val cellNextPos: IntArray,
) {
    val excludeBuf = IntArrayList()
}
