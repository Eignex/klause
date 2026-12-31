package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.MutableIntLongMap

// A shared definition is implied only while every constraint that uses it is implied.
@InternalKlauseApi
class ImpliedFactors {
    private var marks: DynamicBits? = null
    private val definitions = MutableIntLongMap()

    fun mark(start: Int, end: Int) {
        if (start < end) (marks ?: DynamicBits().also { marks = it }).setRange(start, end)
    }

    fun define(variable: Int, start: Int, end: Int, implied: Boolean) {
        if (start < end) {
            if (implied) definitions.put(variable, (start.toLong() shl Int.SIZE_BITS) or end.toLong())
        } else if (!implied && !definitions.isEmpty()) {
            val range = definitions.getOrDefault(variable, -1L)
            if (range < 0L) return
            definitions.remove(variable)
            promote((range ushr Int.SIZE_BITS).toInt(), range.toInt())
        }
    }

    fun promote(start: Int, end: Int) {
        marks?.clearRange(start, end)
    }

    fun mask(count: Int): BooleanArray? {
        val bits = marks ?: return null
        return BooleanArray(count) { it < bits.size && bits[it] }.takeIf { it.any { marked -> marked } }
    }
}
