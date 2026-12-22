package com.eignex.klause.propagation

// Cost and use of admitted integer rows, split by how each row was derived.
internal class IntegerRowQuality {
    private val counts = LongArray(Feature.entries.size * BUCKETS * Outcome.entries.size)

    enum class Feature { Pinned, Steps, Deeper, Length, Lbd }

    enum class Outcome { Rows, Advises, Fires, Useful, Reads }

    fun note(tags: IntArray?, outcome: Outcome) {
        if (tags == null) return
        for (feature in tags.indices) {
            counts[(feature * BUCKETS + tags[feature]) * Outcome.entries.size + outcome.ordinal]++
        }
    }

    fun snapshot(): Map<String, Long> = buildMap {
        for (feature in Feature.entries) for (bucket in 0 until BUCKETS) for (outcome in Outcome.entries) {
            val count = counts[(feature.ordinal * BUCKETS + bucket) * Outcome.entries.size + outcome.ordinal]
            if (count != 0L) put("learningIntegerQuality$feature$bucket$outcome", count)
        }
    }

    companion object {
        private const val BUCKETS = 8

        // Bucket k holds the values of bit length k, the last one everything wider.
        fun bucket(value: Int): Int = minOf(BUCKETS - 1, Int.SIZE_BITS - value.countLeadingZeroBits())
    }
}
