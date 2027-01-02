package com.eignex.klause.cli

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test

@RunWith(Parameterized::class)
class AmplNlModeInverseTrigTest(
    private val operation: Int,
    private val bounds: String,
    private val expected: String,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{2}")
        fun cases(): List<Array<Any>> = listOf(
            arrayOf(49, "0 -3 -2", "atan(-2)"),
            arrayOf(51, "0 -0.5 0.5", "asin(1/2)"),
            arrayOf(53, "0 -0.5 0.5", "acos(-1/2)"),
        )
    }

    @Test
    fun `inverse trigonometric objectives should attain their maxima at the correct endpoint`() {
        val output = optimizeUnary(operation, bounds)

        assertPrints(output, "s OPTIMUM FOUND", "o $expected")
    }
}
