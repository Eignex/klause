package com.eignex.klause.ir

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class StructuralKeyTest {

    @Test
    fun `key ordered pairs should retain signed ordering and source order for ties across arities`() {
        for (size in listOf(0, 1, 31, 32, 33, 129)) {
            val keys = IntArray(size) { index ->
                when (index % 5) {
                    0 -> Int.MAX_VALUE
                    1 -> Int.MIN_VALUE
                    else -> index % 3 - 1
                }
            }
            val expectedOrder = keys.indices.sortedBy { keys[it] }
            val expected = longArrayOf(size.toLong()) + expectedOrder.flatMap { index ->
                listOf(keys[index].toLong(), index.toLong())
            }.toLongArray()

            val actual = StructuralKeyBuilder().apply { pairsByKey(keys) { it.toLong() } }.buildWords()

            assertContentEquals(expected, actual, "size=$size")
        }
    }

    @Test
    fun `ascending pairs should match the key for permuted pairs with stable ties`() {
        val ascending = intArrayOf(Int.MIN_VALUE, -1, -1, Int.MAX_VALUE)
        val permuted = intArrayOf(Int.MAX_VALUE, Int.MIN_VALUE, -1, -1)

        val expected = StructuralKey.of(FactorKind.LINEAR) {
            pairsByKey(permuted) { (it + 3L) % permuted.size }
        }
        val actual = StructuralKey.of(FactorKind.LINEAR) {
            pairsByKey(ascending) { it.toLong() }
        }

        assertEquals(expected, actual)
    }

    private fun key(expectedWords: Int): StructuralKey = StructuralKeyBuilder(expectedWords).apply {
        int(7)
        longs(LongArray(40) { it.toLong() })
        sortedInts(intArrayOf(5, 1, 3))
    }.build(FactorKind.TABLE)

    @Test
    fun `pre-sized builder should produce the same key as an unsized one`() {
        val unsized = key(0)
        val exact = key(45)
        val oversized = key(4096)

        assertEquals(unsized, exact)
        assertEquals(unsized, oversized)
        assertEquals(unsized.hashCode(), exact.hashCode())
    }

    private fun words(expectedWords: Int): LongArray =
        StructuralKeyBuilder(expectedWords).apply { longs(LongArray(40) { it.toLong() }) }.buildWords()

    @Test
    fun `buildWords should hold exactly the appended words regardless of capacity`() {
        // one length word plus 40 elements
        assertEquals(41, words(0).size)
        assertEquals(41, words(41).size)
        assertEquals(41, words(4096).size)
        assertTrue(words(0).contentEquals(words(4096)))
    }
}
