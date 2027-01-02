package com.eignex.klause.cli

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class AmplNlModePowerTest(
    private val exponent: String,
    private val row: String,
    private val bounds: String,
    private val root: String,
    private val algebraicRoot: String,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "exponent={0}")
        fun cases(): List<Array<Any>> = listOf(
            arrayOf("1.5", "4 8", "0 0 6", "4", "root(1;[-64,0,0,1])"),
            arrayOf("-3", "4 -0.125", "0 -3 -1", "-2", "root(1;[8,0,0,1])"),
        )
    }

    @Test
    fun `fixed NL powers should recover the original signed base`() {
        val output = solveSingleNlRow("o5 v0 n$exponent", row, bounds)

        assertTrue(output.lines().any { it == "v x0=$root" || it == "v x0=$algebraicRoot" }, output)
    }
}
