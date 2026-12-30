package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class NativeLearnedPayloadsTest {
    @Test
    fun `a slab whose next doubling exceeds the array range should grow to the requested length`() {
        val current = 1_500_000_000

        assertEquals(current + 1, NativeLearnedPayloads.slabCapacityFor(current, current + 1))
    }

    @Test
    fun `admission should reject a combined live span outside the array range`() {
        val payloads = NativeLearnedPayloads()
        payloads.add(intArrayOf(2))

        assertFailsWith<IllegalArgumentException> { payloads.admissionWork(Int.MAX_VALUE) }
    }

    @Test
    fun `admission should price repacking when only the unreclaimed span exceeds the array range`() {
        val payloads = NativeLearnedPayloads()
        payloads.add(intArrayOf(2))
        payloads.add(intArrayOf(4))
        payloads.release(0)

        val price = payloads.pageFor(1).growthWork(2, Int.MAX_VALUE - 1)

        assertTrue(price > 0L)
    }

    @Test
    fun `remapping should defer when survivors from two pages cannot share a slab`() {
        val payloads = NativeLearnedPayloads()
        repeat(65) { payloads.add(intArrayOf(it)) }
        payloads.pageFor(64).lengths[0] = Int.MAX_VALUE
        val retained = BooleanArray(65) { it == 0 || it == 64 }
        val budget = ReclamationPreparation(Long.MAX_VALUE, Long.MAX_VALUE, { false }, {})

        assertFailsWith<ReclamationPreparation.Deferred> { payloads.prepareRetainedRemap(budget, retained) }
    }

    @Test
    fun `an emptied page should accept clauses again beside its neighbours`() {
        val payloads = NativeLearnedPayloads()
        repeat(192) { payloads.add(intArrayOf(it)) }
        val survivor = payloads[128]
        for (index in 64..127) payloads.release(index)
        payloads.release(127)

        payloads.move(128, 64)
        payloads.addAt(65, intArrayOf(7, 9))

        assertContentEquals(survivor, payloads[64])
        assertContentEquals(intArrayOf(7, 9), payloads[65])
        assertEquals(0, payloads.length(127))
        assertEquals(0, payloads.length(128))
        assertEquals(63, payloads[63][0])
    }

    @Test
    fun `trimming should keep every survivor readable and let the store grow again`() {
        val payloads = NativeLearnedPayloads()
        repeat(64 * 20) { payloads.add(intArrayOf(it, it + 1)) }
        for (index in 3 until payloads.size) payloads.release(index)

        payloads.trimTo(3)
        repeat(64 * 5) { payloads.add(intArrayOf(-it)) }

        for (index in 0 until 3) assertContentEquals(intArrayOf(index, index + 1), payloads[index])
        assertEquals(3 + 64 * 5, payloads.size)
        assertEquals(-(64 * 5 - 1), payloads[payloads.size - 1][0])
    }
}
