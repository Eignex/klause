package com.eignex.klause.factor

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.MutableIntIntMap

// A read-only copy whose missing keys read as `absent`.
@InternalKlauseApi
fun MutableIntIntMap.toIntIntMap(absent: Int): IntIntMap {
    val keys = IntArrayList(size)
    val values = IntArrayList(size)
    forEach { key, value ->
        keys.add(key)
        values.add(value)
    }
    return IntIntMap.build(keys.toIntArray(), values.toIntArray(), absent)
}
