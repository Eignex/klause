package com.eignex.klause.util.work

import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.WorkReservation
import com.eignex.klause.util.latched
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class ArithmeticExecutionTest {
    private val pool = WorkCreditPool(100)
    private var stopped = false
    private val token: ExecutionControl = object : ExecutionControl() {
        override fun isCancelled(): Boolean = stopped || pool.exhausted
        override val admission: ArithmeticWorkSource get() = object : ArithmeticWorkSource {
            override val exhausted get() = pool.exhausted
            override fun reserve(maximum: Int): WorkReservation? = pool.reserve(maximum)
        }
    }
    private val execution = ArithmeticExecution(token) { error("cancelled") }

    @Test
    fun `a refused step should charge the replacement even when the first owner becomes available`() {
        val held = assertNotNull(pool.reserve(100))
        val replacement = ArithmeticBudget(ExecutionControl.Never, 10)
        var refused = false
        val first = object : ArithmeticWorkSource {
            override val exhausted get() = pool.exhausted
            override fun reserve(maximum: Int) = pool.reserve(maximum).also { refused = it == null }
        }
        val control = object : ExecutionControl() {
            private var polls = 0
            override val admission get() = if (refused) replacement.admission else first
            override fun isCancelled(): Boolean {
                if (++polls == 2) held.settle(0)
                return polls > 4
            }
        }
        val cursor = ArithmeticExecution(control) { error("cancelled") }

        cursor.step()

        assertEquals(1L, replacement.spent)
        assertEquals(0L, pool.spent)
    }

    @Test
    fun `a refused step should reach an accounting sink while the first owner stays busy`() {
        val held = assertNotNull(pool.reserve(100))
        var charged = 0L
        val sink = WorkMeter { charged += it }
        val control = object : ExecutionControl() {
            private var polls = 0
            override val admission get() = if (polls == 0) token.admission else null
            override val accounting get() = if (polls == 0) null else sink
            override fun isCancelled() = ++polls > 4
        }
        val cursor = ArithmeticExecution(control) { error("cancelled") }

        cursor.step()
        held.settle(0)

        assertEquals(1L, charged)
        assertEquals(0L, pool.spent)
    }

    @Test
    fun `a refused step should stop on spending the last unit of the replacement budget`() {
        val held = assertNotNull(pool.reserve(100))
        val replacement = ArithmeticBudget(ExecutionControl.Never, 1)
        val control = object : ExecutionControl() {
            private var polls = 0
            override val admission get() = if (polls == 0) token.admission else replacement.admission
            override fun isCancelled() = ++polls > 4
        }
        val cursor = ArithmeticExecution(control) { error("cancelled") }

        assertFailsWith<IllegalStateException> { cursor.step() }
        held.settle(0)

        assertTrue(replacement.limitReached)
        assertEquals(0L, pool.spent)
    }

    @Test
    fun `a callback should release credit and rebind its subsequent work owner`() {
        val second = WorkCreditPool(100)
        val replacement = object : ExecutionControl() {
            override fun isCancelled(): Boolean = second.exhausted
            override val admission = object : ArithmeticWorkSource {
                override val exhausted get() = second.exhausted
                override fun reserve(maximum: Int) = second.reserve(maximum)
            }
        }
        var current = token
        val control = object : ExecutionControl() {
            override fun isCancelled(): Boolean = current()
            override val admission get() = admissionFrom(current)
        }
        val cursor = ArithmeticExecution(control) { error("cancelled") }

        cursor.operation {
            cursor.step()
            cursor.handoff { current = replacement }
            cursor.step()
        }

        assertEquals(1L, pool.spent)
        assertEquals(1L, second.spent)
        assertEquals(99, assertNotNull(pool.reserve(100)).capacity)
    }

    @Test
    fun `replacing a stop predicate should retain the accounting owner allowance`() {
        val owned = ArithmeticExecution(ExecutionControl.Never.withAccounting(token)) { error("allowance") }

        assertFailsWith<IllegalStateException> {
            owned.operation { repeat(101) { owned.step() } }
        }

        assertEquals(100L, pool.spent)
    }

    @Test fun `checkpoint cost should observe a stop without spending additional work`() {
        assertFailsWith<IllegalStateException> {
            execution.operation(8) {
                execution.step()
                stopped = true
                execution.pollingCost(8)
            }
        }

        assertEquals(1L, pool.spent)
        assertEquals(99, assertNotNull( pool.reserve(100)).capacity)
    }

    @Test
    fun `bulk admission should stop at the exact containing allowance`() {
        var admitted = 0

        assertFailsWith<IllegalStateException> {
            execution.operation { execution.advance(101) { admitted += it } }
        }

        assertEquals(100, admitted)
        assertEquals(100L, pool.spent)
        assertTrue(pool.exhausted)
    }

    @Test
    fun `an observed stop should remain latched until the active operation exits`() {
        assertFailsWith<IllegalStateException> {
            execution.operation {
                stopped = true
                assertFailsWith<IllegalStateException> { execution.checkpoint() }
                stopped = false
            }
        }

        assertEquals(0L, pool.spent)
    }

    @Test
    fun `an opaque checkpoint should permit a later caller invocation`() {
        var cancelled = true
        val opaque = ArithmeticExecution(ExecutionControl { cancelled }) { error("cancelled") }
        assertFailsWith<IllegalStateException> { opaque.checkpoint() }
        cancelled = false

        opaque.checkpoint()
    }

    @Test
    fun `nested operations should settle only admitted work at exit`() {
        execution.operation {
            repeat(3) { execution.step() }
            execution.operation { execution.step() }
        }

        assertEquals(4L, pool.spent)
        assertEquals(96, assertNotNull(pool.reserve(100)).capacity)
    }

    @Test
    fun `exceptional exits should release unused capacity and retain spent work`() {
        val failure = IllegalArgumentException("arithmetic failed")

        val caught = assertFailsWith<IllegalArgumentException> {
            execution.operation {
                execution.step()
                throw failure
            }
        }

        assertSame(failure, caught)
        assertEquals(1L, pool.spent)
        assertEquals(99, assertNotNull(pool.reserve(100)).capacity)
    }

    @Test
    fun `cleanup cancellation should preserve the primary arithmetic failure`() {
        val failure = IllegalArgumentException("arithmetic failed")

        val caught = assertFailsWith<IllegalArgumentException> {
            execution.operation {
                execution.step()
                stopped = true
                throw failure
            }
        }

        assertSame(failure, caught)
        assertEquals(1, caught.suppressedExceptions.size)
        assertEquals(1L, pool.spent)
    }

    @Test
    fun `containing exhaustion should prevent publication without overspending`() {
        var published = false

        assertFailsWith<IllegalStateException> {
            execution.operation(64) {
                repeat(101) { execution.step() }
                published = true
            }
        }

        assertFalse(published)
        assertEquals(100L, pool.spent)
        assertTrue(pool.exhausted)
    }

    @Test
    fun `a prepared operation should settle before every pause`() {
        val pending = execution.iterator(sequence {
            repeat(3) {
                execution.step()
                yield(it)
            }
        }.iterator())

        assertEquals(0, pending.next())
        assertEquals(1L, pool.spent)
        stopped = true

        assertFailsWith<IllegalStateException> { pending.next() }
        assertEquals(1L, pool.spent)
    }

    @Test
    fun `a live deadline should prevent publication inside a short final batch`() {
        val clock = TestTimeSource()
        val timed = ArithmeticExecution(ExecutionControl.until(clock.markNow() + 1.seconds)) { error("deadline") }

        assertFailsWith<IllegalStateException> {
            timed.operation {
                timed.step()
                clock += 1.seconds
            }
        }
    }
}
