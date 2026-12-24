package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertTrue

class MipOneNormModeTest {
    @Test
    fun `the numerical MPS one norm should apply slack to the sum once`() {
        val output = solveMip(oneNorm(x = -2, y = 3), "--source-absolute-tolerance", "0.125")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("v X=-2 Y=3 N=5.125" in output.lines(), output)
    }

    @Test
    fun `a relative MPS one norm should widen the sum of magnitudes`() {
        val output = solveMip(
            oneNorm(x = -1, y = 2),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3",
        )

        assertTrue("v X=-1 Y=2 N=6" in output.lines(), output)
    }

    @Test
    fun `the LP one norm should sum the magnitudes of signed coordinates`() {
        val output = solveMip(
            lpSource("n = NORM ( 1 ) ( x, y )", "x = -2", "y = 3", maximize = "n"),
            "--exact", suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 5" in output.lines(), output)
    }

    private fun oneNorm(x: Int, y: Int): String = """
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
         FX B X $x
         FX B Y $y
        GENCONS
         NORM 1
            N
            X
            Y
        ENDATA
    """.trimIndent()
}
