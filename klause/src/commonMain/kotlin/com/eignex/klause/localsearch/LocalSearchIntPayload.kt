package com.eignex.klause.localsearch

internal class LocalSearchIntPayload(private val size: Int, smallCounts: Boolean) {
    private var bytes = if (smallCounts) ByteArray(size) else null
    private var values = if (smallCounts) null else IntArray(size)

    val array: IntArray
        get() {
            values?.let { return it }
            val packed = checkNotNull(bytes)
            val out = IntArray(size) { packed[it].toInt() and 0xff }
            values = out
            bytes = null
            return out
        }

    operator fun get(id: Int): Int {
        val packed = bytes ?: return checkNotNull(values)[id]
        return packed[id].toInt() and 0xff
    }

    operator fun set(id: Int, payload: Int) {
        val packed = bytes
        if (packed == null) checkNotNull(values)[id] = payload else packed[id] = payload.toByte()
    }
}
