package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class AmplNlModeTest {
    @Test
    fun `the NL CLI should optimize a mixed affine objective in source units`() {
        val file = File.createTempFile("klause-nl", ".nl").apply {
            writeText(
                """
                g3 1 1 0
                 2 1 1 0 0
                 0 0
                 0 0
                 0 0 0
                 0 0 0 1
                 0 1 0 0 0
                 2 2
                 0 0
                 0 0 0 0 0
                C0
                n0
                O0 1
                n2
                r
                1 5
                b
                0 0 10
                0 0 4
                k1
                1
                J0 2
                0 1
                1 2
                G0 2
                0 1
                1 3
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 9" in output.lines(), output)
        assertTrue("v x0=1 x1=2" in output.lines(), output)
    }
}
