package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertTrue

class MipOrderedSetModeTest {
    @Test
    fun `an ordered pair must be adjacent in weight order`() {
        val output = solveMip(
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
            "--exact",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1" in output.lines(), output)
    }

    @Test
    fun `a semi continuous LP column should retain the gap above zero`() {
        val output = solveMip(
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
            "--exact",
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("v x=2" in output.lines(), output)
    }

    @Test
    fun `a fixed real should retain the numerical semi continuous optimum`() {
        val output = solveMip(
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
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/8",
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(kotlin.math.abs(objective - 1.3) < 1e-4, output)
    }

    @Test
    fun `a numerical semi integer should apply active bound slack before rounding`() {
        val output = solveMip(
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

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v X=1" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should keep an ordered set in the working source`() {
        val output = solveMip(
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
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1e-7",
            suffix = ".lp",
        )

        assertTrue("o 1" in output.lines(), output)
    }
}
