package com.eignex.klause.theory

import com.eignex.klause.ir.SourceRealId
import kotlin.test.Test
import kotlin.test.assertEquals

class EncodingAttributionTest {
    @Test
    fun `reindexing should retain the original coordinate pairs in encoder order`() {
        val first = SourceRealId(Int.MAX_VALUE) to TheoryRealId(0)
        val second = SourceRealId(0) to TheoryRealId(Int.MAX_VALUE)
        val mapping = linkedMapOf(first, second)
        val attribution = EncodingAttribution(
            0, emptyList(), emptyList(), mapping.keys.toList(), realEmbeddings = mapping,
        )

        mapping.clear()
        val reindexed = attribution.atFactorIndex(1)

        assertEquals(listOf(first, second), reindexed.realEmbeddings.toList())
    }
}
