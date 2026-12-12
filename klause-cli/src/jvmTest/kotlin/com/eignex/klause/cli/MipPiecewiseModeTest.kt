package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MipPiecewiseModeTest {
    @Test
    fun `a piecewise LP jump should admit either incident value at the breakpoint`() {
        val file = File.createTempFile("klause-piecewise", ".lp").apply {
            writeText(
                """
                Maximize y
                Subject To
                Bounds
                    x = 1
                General Constraints
                    jump: y = PWL ( x ) : (0, 0) (1, 0) (1, 4) (2, 4)
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 4" in output.lines(), output)
    }

    @Test
    fun `the LP PWL section should use its stated extrapolation slope`() {
        val file = File.createTempFile("klause-piecewise", ".lp").apply {
            writeText(
                """
                Maximize
                    y
                Subject To
                Bounds
                    x = 2
                Pwl
                    bounds: y = x 0.5 (3, 1) (3, 3) (5, 4) (5, 5) -1
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 0.5" in output.lines(), output)
    }

    @Test
    fun `a piecewise MPS graph should extrapolate along its last segment`() {
        val file = File.createTempFile("klause-piecewise", ".mps").apply {
            writeText(
                """
                NAME EXTRAPOLATE
                ROWS
                 N OBJ
                COLUMNS
                 MIN OBJ 0
                 Y OBJ 1
                 Z OBJ 0
                BOUNDS
                 FX BND MIN 3
                GENCONS
                 PWL GRAPH
                 MIN Y
                    0 0
                    1 1
                    2 4
                  MIN RESULT
                    Z
                    Y
                    6
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 7" in output.lines(), output)
        assertTrue("v MIN=3 Y=7 Z=6" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should widen the value of an LP piecewise graph`() {
        val file = File.createTempFile("klause-piecewise", ".lp").apply {
            writeText(
                """
                Maximize y
                Subject To
                Bounds
                    x = 1
                Generals
                    x
                General Constraints
                    y = PWL ( x ) : (0, 0) (2, 4)
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "0",
                "--source-relative-tolerance", "1/3")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("o 4" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should admit a piecewise MPS segment near its endpoint`() {
        val file = File.createTempFile("klause-piecewise", ".mps").apply {
            writeText(
                """
                NAME STEP
                OBJSENSE MAX
                ROWS
                 N OBJ
                COLUMNS
                 MARK0 'MARKER' 'INTORG'
                 X OBJ 0
                 MARK1 'MARKER' 'INTEND'
                 Y OBJ 1
                BOUNDS
                 FX B X 5
                GENCONS
                 PWL GRAPH
                 X Y
                    0 0
                    9 0
                    9 9
                    18 9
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

        assertTrue("v X=6 Y=18" in output.lines(), output)
    }
}
