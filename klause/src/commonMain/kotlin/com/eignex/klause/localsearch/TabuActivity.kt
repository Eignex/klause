package com.eignex.klause.localsearch

internal class TabuActivity(val size: Int, private var slots: IntArray?, private var counts: IntArray) {
    val sparse: Boolean get() = slots != null

    fun array(): IntArray {
        val indices = slots ?: return counts
        val out = IntArray(size)
        for (i in indices.indices) out[indices[i]] = counts[i]
        counts = out
        slots = null
        return out
    }

    fun restoreSteps(put: (Int, Int) -> Unit): Sequence<Unit> = sequence {
        val indices = checkNotNull(slots)
        val values = counts
        for (i in indices.indices) {
            if (i % INITIALIZATION_BATCH == 0) yield(Unit)
            put(indices[i], values[i])
        }
    }

    companion object {
        fun dense(counts: IntArray): TabuActivity = TabuActivity(counts.size, null, counts)
    }
}
