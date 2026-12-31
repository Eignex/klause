package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.work.ArithmeticBudget
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class QuadraticControlTest {
    @Test
    fun `quadratic matrix admission should stop on the caller work budget`() {
        val budget = ArithmeticBudget(ExecutionControl.Never, 0L)
        val control = QuadraticControl(budget)

        val stop = assertFailsWith<QuadraticInterrupted> { control.matrix(513) }

        assertEquals(QuadraticStop.CANCELLED, stop.reason)
    }

    @Test
    fun `local work admission should precede the containing debit`() {
        var charged = 0L
        val control = QuadraticControl(ExecutionControl(accounting = WorkMeter { charged += it }), maximumWork = 0)

        val stop = assertFailsWith<QuadraticInterrupted> { control.step() }

        assertEquals(QuadraticStop.WORK_LIMIT, stop.reason)
        assertEquals(0L, charged)
    }
}
