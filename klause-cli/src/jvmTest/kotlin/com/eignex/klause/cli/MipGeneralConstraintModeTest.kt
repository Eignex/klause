package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertTrue

class MipGeneralConstraintModeTest {
    @Test
    fun `a continuous LP minimum should retain its source optimum`() {
        val output = solveMip(
            lpSource("g: m = MIN ( x , y , 3 )", "0 <= x <= 5", "0 <= y <= 5", maximize = "m", row = "x + y <= 5"),
            "--exact", suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 2.5" in output.lines(), output)
    }

    @Test
    fun `an MPS logical constraint should tag its operands and result as binary`() {
        val output = solveMip(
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
            "--exact", "--unbounded-int-hi", "0",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 1" in output.lines(), output)
    }

    @Test
    fun `a numerical scalar extremum should retain a source accepted optimum`() {
        val output = solveMip(lpSource("m = MAX ( 1 )", maximize = "m"), suffix = ".lp")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a relative LP extremum should widen around a negative value`() {
        val output = solveMip(
            lpSource("m = MIN ( -8 )", "m free", minimize = "m"),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3", suffix = ".lp",
        )

        assertTrue("o -16" in output.lines(), output)
    }

    @Test
    fun `an LP extremum should retain absolute slack alongside relative tolerance`() {
        val output = solveMip(
            lpSource("m = MAX ( 0 )", maximize = "m"),
            "--source-absolute-tolerance", "2", "--source-relative-tolerance", "1/3", suffix = ".lp",
        )

        assertTrue("o 2" in output.lines(), output)
    }
}
