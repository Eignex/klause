package com.eignex.klause.propagation

import kotlin.test.Test
import kotlin.test.assertEquals

class PropagationQueueTest {
    @Test
    fun `stamp growth should reach the requested count when doubling would overflow`() {
        val current = 1 shl 30
        val required = current + 1

        assertEquals(required, PropagationQueue.nextStampCapacity(current, required))
    }
}
