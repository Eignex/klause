package com.eignex.klause.cli

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class LpMipFunctionsModeTest(private val quadratic: Boolean) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "quadratic={0}")
        fun variants(): List<Boolean> = listOf(false, true)
    }

    @Test
    fun `an exact LP function should share the indicator column with its objective`() {
        val row = if (quadratic) "[ x^2 ] <= 4" else ""
        val file = File.createTempFile("lp-function", ".lp").apply {
            writeText(
                """
                Maximize
                    b
                Subject To
                    b = 1 -> x <= 2
                    $row
                Bounds
                    x = 0
                General Constraints
                    y = SIN ( x )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("o 1" in output.lines(), output)
        assertTrue("v b=1 x=0 y=0" in output.lines(), output)
    }
}
