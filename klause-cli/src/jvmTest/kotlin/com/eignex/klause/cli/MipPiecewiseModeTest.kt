package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertTrue

class MipPiecewiseModeTest {
    @Test
    fun `a piecewise LP jump should admit either incident value at the breakpoint`() {
        val output = solveMip(
            """
            Maximize y
            Subject To
            Bounds
                x = 1
            General Constraints
                jump: y = PWL ( x ) : (0, 0) (1, 0) (1, 4) (2, 4)
            End
            """.trimIndent(),
            "--exact",
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 4" in output.lines(), output)
    }

    @Test
    fun `the LP PWL section should use its stated extrapolation slope`() {
        val output = solveMip(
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
            "--exact",
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 0.5" in output.lines(), output)
    }

    @Test
    fun `a piecewise MPS graph should extrapolate along its last segment`() {
        val output = solveMip(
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
            "--exact",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 7" in output.lines(), output)
        assertTrue("v MIN=3 Y=7 Z=6" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should widen the value of an LP piecewise graph`() {
        val output = solveMip(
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
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3",
            suffix = ".lp",
        )

        assertTrue("o 4" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should admit a piecewise MPS segment near its endpoint`() {
        val output = solveMip(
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
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3",
        )

        assertTrue("v X=6 Y=18" in output.lines(), output)
    }
}
