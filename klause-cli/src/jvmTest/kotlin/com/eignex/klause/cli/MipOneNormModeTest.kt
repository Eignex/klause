package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MipOneNormModeTest {
    @Test
    fun `the numerical MPS one norm should apply slack to the sum once`() {
        val file = File.createTempFile("klause-one-norm", ".mps").apply {
            writeText(
                """
                NAME NORM
                OBJSENSE MAX
                ROWS
                 N OBJ
                COLUMNS
                 MARK0 'MARKER' 'INTORG'
                 X OBJ 0
                 Y OBJ 0
                 MARK1 'MARKER' 'INTEND'
                 N OBJ 1
                BOUNDS
                 FX B X -2
                 FX B Y 3
                GENCONS
                 NORM 1
                    N
                    X
                    Y
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "0.125")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("v X=-2 Y=3 N=5.125" in output.lines(), output)
    }

    @Test
    fun `a relative MPS one norm should widen the sum of magnitudes`() {
        val file = File.createTempFile("klause-one-norm", ".mps").apply {
            writeText(
                """
                NAME NORM
                OBJSENSE MAX
                ROWS
                 N OBJ
                COLUMNS
                 MARK0 'MARKER' 'INTORG'
                 X OBJ 0
                 Y OBJ 0
                 MARK1 'MARKER' 'INTEND'
                 N OBJ 1
                BOUNDS
                 FX B X -1
                 FX B Y 2
                GENCONS
                 NORM 1
                    N
                    X
                    Y
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "0",
                "--source-relative-tolerance", "1/3")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("v X=-1 Y=2 N=6" in output.lines(), output)
    }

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
