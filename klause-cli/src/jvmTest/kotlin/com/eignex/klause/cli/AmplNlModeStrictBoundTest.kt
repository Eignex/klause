package com.eignex.klause.cli

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class AmplNlModeStrictBoundTest(
    private val operation: Int,
    private val lower: String,
    private val upper: String,
    private val work: Int,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "operation={0} upper={2}")
        fun cases(): List<Array<Any>> = listOf(
            arrayOf(50, "-0.75", "0.75", 20_000),
            arrayOf(79, "0", "1", 5_000),
        )
    }

    @Test
    fun `an exact increasing NL objective should leave a strict upper bound unattained`() {
        val output = optimizeUnary(
            operation, "0 $lower $upper", logical = "o22\nv0\nn$upper",
            options = listOf("--param", "nra-work-limit=$work"),
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }
}
