package com.eignex.klause.util.work

import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ScanMeterTest {
    @Test
    fun `pending visits should observe a quota independently of the stop predicate`() {
        val budget = PresolveBudget(10L)
        val control = budget.slice(10L) and ExecutionControl { false }
        val scan = ScanMeter(control)
        repeat(3) { assertTrue(scan.visit(3L)) }

        assertFalse(scan.visit(1L))

        assertEquals(10L, budget.spent())
    }
}
