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
}
