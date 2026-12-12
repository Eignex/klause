package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LpModeTest {
    @Test
    fun `the file extension should select the numerical LP reader`() {
        val file = File.createTempFile("klause-lp", ".lp").apply {
            writeText(
                """
                Maximize
                    profit: 3 x + 2 b + 5
                Subject To
                    cap: x <= 4
                    guard: b = 1 -> x <= 2
                Bounds
                    0 <= x <= 10
                Generals
                    x
                Binaries
                    b
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout { assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath))) }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 17" in output.lines(), output)
        assertTrue("v x=4 b=0" in output.lines(), output)
        assertTrue("lp-decimal-semantics-v1" in output, output)
    }

    @Test
    fun `the explicit format should select LP exact source semantics`() {
        val file = File.createTempFile("klause-lp", ".txt").apply {
            writeText(
                """
                Minimize
                    x
                Subject To
                    3 x = 1
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--format", "lp", "--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1/3" in output.lines(), output)
        assertTrue("v x=1/3" in output.lines(), output)
        assertTrue("c optimizationStatus=attained-optimum" in output.lines(), output)
    }
}
