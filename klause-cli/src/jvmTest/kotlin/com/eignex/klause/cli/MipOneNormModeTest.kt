package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MipOneNormModeTest {
    @Test
    fun `the LP one norm should sum the magnitudes of signed coordinates`() {
        val file = File.createTempFile("klause-one-norm", ".lp").apply {
            writeText(
                """
                Maximize
                    n
                Subject To
                Bounds
                    x = -2
                    y = 3
                General Constraints
                    n = NORM ( 1 ) ( x, y )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 5" in output.lines(), output)
    }
}
