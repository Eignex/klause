package com.eignex.klause.localsearch

import com.eignex.util.collections.Bits

internal class LocalSearchDegreeState(private val size: Int, binary: Boolean) {
    private var bits = if (binary) Bits(size) else null
    private var values = if (binary) null else IntArray(size)

    val compact: Boolean get() = bits != null

    val array: IntArray
        get() {
            values?.let { return it }
            val out = IntArray(size)
            checkNotNull(bits).forEachSet { out[it] = 1 }
            values = out
            bits = null
            return out
        }

    operator fun get(id: Int): Int {
        val packed = bits ?: return checkNotNull(values)[id]
        return if (packed[id]) 1 else 0
    }

    operator fun set(id: Int, degree: Int) {
        val packed = bits
        if (packed == null) {
            checkNotNull(values)[id] = degree
        } else if (degree > 0) {
            packed.set(id)
        } else {
            packed.clear(id)
        }
    }
}
