package com.eignex.klause.cli

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class MipFunctionsModeMaximumTest(
    private val row: String,
    private val bounds: String,
    private val expected: Double,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun cases(): List<Array<Any>> = listOf(
            arrayOf("y = SIN ( x )", "-2 <= x <= 2", 1.0),
            arrayOf("y = EXPA ( 2 ^ x )", "1 <= x <= 2", 4.0),
        )
    }

    @Test
    fun `numerical LP functions should report the maximum in source units`() {
        val output = solveLp(lpSource(row, bounds, "y free", maximize = "y"), *functionWork)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - expected) < 0.0001, output)
    }
}
