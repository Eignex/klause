package com.eignex.klause.presolve

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticExecution
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class PresolveScanTest {
    @Test
    fun `an arithmetic checkpoint should bypass the scalar polling countdown`() {
        val budget = PresolveBudget(100)
        var stopped = false
        val scan = PresolveScan(budget.slice(100) or ExecutionControl { stopped })
        val execution = ArithmeticExecution(scan) { error("cancelled") }

        assertFailsWith<IllegalStateException> {
            execution.operation(16) {
                execution.step()
                stopped = true
                repeat(16) { execution.step() }
            }
        }
    }

    @Test
    fun `closing a scalar scan should force observation of a newly requested stop`() {
        var stopped = false
        val scan = PresolveScan(ExecutionControl { stopped })
        assertFalse(scan.poll())
        stopped = true

        scan.close()

        assertTrue(scan.poll())
    }
}
