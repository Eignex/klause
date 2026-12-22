package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertTrue

class MipOneNormModeTest {
    @Test
    fun `the numerical MPS one norm should apply slack to the sum once`() {
        val output = solveMip(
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
            "--source-absolute-tolerance", "0.125",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("v X=-2 Y=3 N=5.125" in output.lines(), output)
    }

    @Test
    fun `a relative MPS one norm should widen the sum of magnitudes`() {
        val output = solveMip(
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
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3",
        )

        assertTrue("v X=-1 Y=2 N=6" in output.lines(), output)
    }

    @Test
    fun `the LP one norm should sum the magnitudes of signed coordinates`() {
        val output = solveMip(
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
            "--exact",
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 5" in output.lines(), output)
    }
}
