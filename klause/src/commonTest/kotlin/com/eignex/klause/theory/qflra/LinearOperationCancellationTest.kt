package com.eignex.klause.theory.qflra

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class LinearOperationCancellationTest {
    @Test
    fun `a known stop should remain observable at every scalar checkpoint`() {
        var cancelled = false
        val token = LinearOperationCancellation({ ExecutionControl.Never }) { cancelled }
        token.begin()
        assertFalse(token.poll())
        cancelled = true
        assertTrue(token())

        repeat(3) { assertTrue(token.poll()) }
    }

    @Test
    fun `polls outside an operation should observe every source change`() {
        var cancelled = false
        val token = LinearOperationCancellation({ ExecutionControl { cancelled } }) { false }

        assertFalse(token.poll())
        cancelled = true
        assertTrue(token.poll())
        cancelled = false
        assertFalse(token.poll())
    }

    @Test
    fun `a containing checkpoint should observe a stop within an unfinished loop batch`() {
        var stopped = false
        val token = LinearOperationCancellation({ ExecutionControl { stopped } }) { false }
        token.begin()
        assertFalse(token.poll())
        stopped = true

        assertTrue(token())
    }

    @Test
    fun `an operation stop should remain latched until the next operation`() {
        var expired = true
        val token = LinearOperationCancellation({ ExecutionControl { expired } }) { false }
        token.begin()
        assertTrue(token())
        expired = false
        assertTrue(token())

        token.end()
        token.begin()

        assertFalse(token())
    }

    @Test
    fun `a private deadline should release without renewing the containing deadline`() {
        val clock = TestTimeSource()
        val containing = ExecutionControl.until(clock.markNow() + 4.seconds)
        var operation = containing or ExecutionControl.until(clock.markNow() + 1.seconds)
        val token = LinearOperationCancellation({ operation }) { containing() }
        token.begin()
        clock += 2.seconds
        assertTrue(token())
        assertFalse(containing())
        token.end()
        operation = containing or ExecutionControl.until(clock.markNow() + 8.seconds)
        token.begin()
        assertEquals(containing.deadline(), token.deadline())
        assertFalse(token())
        clock += 3.seconds
        token.end()

        assertTrue(token())
    }

    @Test
    fun `operation exit should poll a stop before the next numerical batch`() {
        var cancelled = false
        val token = LinearOperationCancellation({ ExecutionControl { cancelled } }) { false }
        token.begin()
        assertFalse(token())
        cancelled = true

        token.end()

        assertTrue(token())
    }
}
