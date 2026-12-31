package com.eignex.klause.util.work

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class PollStrideTest {
    @Test
    fun `a batch should leave the next call or work poll at the scalar position`() {
        for (priorWork in listOf(1L, 6L)) {
            val scalar = PollStride(calls = 5, units = 8L)
            val batched = PollStride(calls = 5, units = 8L)
            for (stride in listOf(scalar, batched)) {
                assertTrue(stride.due())
                assertFalse(stride.due(priorWork))
            }

            val taken = batched.takeBeforePoll(Int.MAX_VALUE)

            assertTrue(taken > 0)
            repeat(taken) { assertFalse(scalar.due()) }
            assertTrue(scalar.due())
            assertTrue(batched.due())
        }
    }

    @Test
    fun `a short batch should leave room for the rest of the stride`() {
        val stride = PollStride(calls = 5, units = 8L)
        assertTrue(stride.due())

        val first = stride.takeBeforePoll(1)

        assertEquals(1, first)
        assertTrue(stride.takeBeforePoll(Int.MAX_VALUE) > 0)
        assertTrue(stride.due())
    }
}
