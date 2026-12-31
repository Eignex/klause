package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class CancellationTest {
    @Test
    fun `a deadline should observe its supplied time source`() {
        val clock = TestTimeSource()
        val stop = Cancellation.until( clock.markNow() + 2.seconds)
        assertFalse(stop())
        clock += 2.seconds
        assertTrue(stop())
    }
}
