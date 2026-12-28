package com.eignex.klause.propagation

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertSame

class FinitePropagationWorkTest {
    @Test
    fun `a failed nested operation should restore the containing stop`() {
        val work = FinitePropagationWork()
        val parent = ExecutionControl { false }
        work.cancellation = parent

        assertFailsWith<IllegalStateException> {
            work.withCancellation(ExecutionControl { true }) { error("failed operation") }
        }

        assertSame(parent, work.cancellation)
        work.checkNow()
    }
}
