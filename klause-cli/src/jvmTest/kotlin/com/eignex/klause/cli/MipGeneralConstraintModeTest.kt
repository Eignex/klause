package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertTrue

class MipGeneralConstraintModeTest {
    @Test
    fun `a continuous LP minimum should retain its source optimum`() {
        val output = solveMip(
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
            "--exact",
            suffix = ".lp",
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
        val output = solveMip(
            """
            Maximize m
            Subject To
            General Constraints
                m = MAX ( 1 )
            End
            """.trimIndent(),
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a relative LP extremum should widen around a negative value`() {
        val output = solveMip(
            """
            Minimize m
            Subject To
            Bounds
                m free
            General Constraints
                m = MIN ( -8 )
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3",
            suffix = ".lp",
        )

        assertTrue("o -16" in output.lines(), output)
    }

    @Test
    fun `an LP extremum should retain absolute slack alongside relative tolerance`() {
        val output = solveMip(
            """
            Maximize m
            Subject To
            General Constraints
                m = MAX ( 0 )
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "2", "--source-relative-tolerance", "1/3",
            suffix = ".lp",
        )

        assertTrue("o 2" in output.lines(), output)
    }
}
