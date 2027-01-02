package com.eignex.klause.localsearch.factor.table.internals

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

// The positions each variable of a sequence occupies, ascending.
internal fun positionsByVariable(seq: IntArray): MutableIntObjectMap<IntArray> {
    val positions = MutableIntObjectMap<IntArrayList>()
    for (i in seq.indices) positions.getOrPut(seq[i]) { IntArrayList() }.add(i)
    val out = MutableIntObjectMap<IntArray>()
    positions.forEach { v, at -> out.put(v, at.toIntArray()) }
    return out
}
