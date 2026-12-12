package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MipGeneralConstraintModeTest {
    @Test
    fun `a continuous LP minimum should retain its source optimum`() {
        val file = File.createTempFile("klause-extremum", ".lp").apply {
            writeText(
                """
                Maximize
                    m
                Subject To
                    x + y <= 5
                Bounds
                    0 <= x <= 5
                    0 <= y <= 5
                General Constraints
                    g: m = MIN ( x , y , 3 )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 2.5" in output.lines(), output)
    }

    @Test
    fun `an MPS logical constraint should tag its operands and result as binary`() {
        val file = File.createTempFile("klause-logical", ".mps").apply {
            writeText(
                """
                NAME LOGIC_TEST
                ROWS
                 N  OBJ
                 G  FORCE
                COLUMNS
                 R OBJ 1
                 X FORCE 1
                 Y OBJ 0
                RHS
                 RHS FORCE 1
                GENCONS
                 OR
                    R
                    X
                    Y
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("--exact", "-p", "1", "-e", "cp", "--unbounded-int-hi", "0")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1" in output.lines(), output)
    }

    @Test
    fun `a numerical scalar extremum should retain a source accepted optimum`() {
        val file = File.createTempFile("klause-extremum", ".lp").apply {
            writeText(
                """
                Maximize m
                Subject To
                General Constraints
                    m = MAX ( 1 )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a relative LP extremum should widen around a negative value`() {
        val file = File.createTempFile("klause-extremum", ".lp").apply {
            writeText(
                """
                Minimize m
                Subject To
                Bounds
                    m free
                General Constraints
                    m = MIN ( -8 )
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

        assertTrue("o -16" in output.lines(), output)
    }

    @Test
    fun `an LP extremum should retain absolute slack alongside relative tolerance`() {
        val file = File.createTempFile("klause-extremum", ".lp").apply {
            writeText(
                """
                Maximize m
                Subject To
                General Constraints
                    m = MAX ( 0 )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "2",
                "--source-relative-tolerance", "1/3")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("o 2" in output.lines(), output)
    }
}
