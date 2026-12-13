package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MipOrderedSetModeTest {
    @Test
    fun `an ordered pair must be adjacent in weight order`() {
        val file = File.createTempFile("klause-sos", ".mps").apply {
            writeText(
                """
                NAME SOS_TEST
                OBJSENSE MAX
                ROWS
                 N  OBJ
                COLUMNS
                 A OBJ 1
                 B OBJ 0
                 C OBJ 1
                BOUNDS
                 UP RHS A 1
                 FX RHS B 0
                 UP RHS C 1
                SOS
                 S2 ORDER
                   A 1
                   C 3
                   B 2
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1" in output.lines(), output)
    }

    @Test
    fun `a semi continuous LP column should retain the gap above zero`() {
        val file = File.createTempFile("klause-semi", ".lp").apply {
            writeText(
                """
                Minimize
                    x
                Subject To
                    x >= 1
                Bounds
                    2 <= x <= 5
                Semi-Continuous
                    x
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("v x=2" in output.lines(), output)
    }

    @Test
    fun `a fixed real should retain the numerical semi continuous optimum`() {
        val file = File.createTempFile("klause-semi", ".lp").apply {
            writeText(
                """
                Minimize
                    x
                Subject To
                    x >= 0.5
                Bounds
                    1.3 <= x <= 2
                    y = 0
                Semi-Continuous
                    x
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "0",
                "--source-relative-tolerance", "1/8", file.absolutePath)
            assertEquals(0, runCli(options))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a numerical semi integer should apply active bound slack before rounding`() {
        val file = File.createTempFile("klause-semi", ".mps").apply {
            writeText(
                """
                NAME SEMI
                ROWS
                 E FIXED
                COLUMNS
                   X FIXED 1
                RHS
                   RHS FIXED 1
                BOUNDS
                 LO BND X 1.00000001
                 SI BND X 4
                ENDATA
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v X=1" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should keep an ordered set in the working source`() {
        val file = File.createTempFile("klause-sos", ".lp").apply {
            writeText(
                """
                Maximize
                    a + b
                Subject To
                    0.9 x - y = 0
                Bounds
                    x = 10
                    y = 9
                Binary
                    a b
                General
                    x y
                SOS
                    order: S1:: a:1 b:2
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            val options = arrayOf("-p", "1", "-e", "cp", "--source-absolute-tolerance", "0",
                "--source-relative-tolerance", "1e-7")
            assertEquals(0, runCli(options + file.absolutePath))
        }

        assertTrue("o 1" in output.lines(), output)
    }
}
