package com.eignex.klause.cli

import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertTrue

class MipConstraintsModeTest {
    @Test
    fun `a continuous LP minimum should retain its source optimum`() {
        val output = solveMip(
            lpSource("g: m = MIN ( x , y , 3 )", "0 <= x <= 5", "0 <= y <= 5", maximize = "m", row = "x + y <= 5"),
            "--exact", suffix = ".lp",
        )
        assertPrints(output, "s OPTIMUM FOUND", "o 2.5")
    }

    @Test
    fun `an MPS logical constraint should tag its operands and result as binary`() {
        val output = solveMip(
            "NAME LOGIC_TEST\nROWS\n N OBJ\n G FORCE\nCOLUMNS\n R OBJ 1\n X FORCE 1\n Y OBJ 0\n" +
                "RHS\n RHS FORCE 1\nGENCONS\n OR\n  R\n  X\n  Y\nENDATA",
            "--exact", "--unbounded-int-hi", "0",
        )
        assertPrints(output, "s OPTIMUM FOUND", "o 1")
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

    @Test
    fun `the numerical MPS one norm should apply slack to the sum once`() {
        val output = solveMip(oneNorm(x = -2, y = 3), "--source-absolute-tolerance", "0.125")
        assertPrints(output, "s OPTIMUM FOUND", "v X=-2 Y=3 N=5.125")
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
        assertPrints(output, "s OPTIMUM FOUND", "o 5")
    }

    @Test
    fun `an ordered pair must be adjacent in weight order`() {
        val output = solveMip(
            "NAME SOS_TEST\nOBJSENSE MAX\nROWS\n N OBJ\nCOLUMNS\n A OBJ 1\n B OBJ 0\n C OBJ 1\n" +
                "BOUNDS\n UP RHS A 1\n FX RHS B 0\n UP RHS C 1\nSOS\n S2 ORDER\n  A 1\n  C 3\n  B 2\nENDATA",
            "--exact",
        )
        assertPrints(output, "s OPTIMUM FOUND", "o 1")
    }

    @Test
    fun `a semi continuous LP column should retain the gap above zero`() {
        val output = solveMip(
            "Minimize\n x\nSubject To\n x >= 1\nBounds\n 2 <= x <= 5\nSemi-Continuous\n x\nEnd",
            "--exact", suffix = ".lp",
        )
        assertPrints(output, "s OPTIMUM FOUND", "v x=2")
    }

    @Test
    fun `a fixed real should retain the numerical semi continuous optimum`() {
        val output = solveMip(
            "Minimize\n x\nSubject To\n x >= 0.5\nBounds\n 1.3 <= x <= 2\n y = 0\nSemi-Continuous\n x\nEnd",
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/8", suffix = ".lp",
        )
        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - 1.3) < 1e-4, output)
    }

    @Test
    fun `a numerical semi integer should apply active bound slack before rounding`() {
        val output = solveMip(
            "NAME SEMI\nROWS\n E FIXED\nCOLUMNS\n X FIXED 1\nRHS\n RHS FIXED 1\n" +
                "BOUNDS\n LO BND X 1.00000001\n SI BND X 4\nENDATA",
        )
        assertPrints(output, "s SATISFIABLE", "v X=1")
    }

    @Test
    fun `relative tolerance should keep an ordered set in the working source`() {
        val output = solveMip(
            "Maximize\n a + b\nSubject To\n 0.9 x - y = 0\nBounds\n x = 10\n y = 9\n" +
                "Binary\n a b\nGeneral\n x y\nSOS\n order: S1:: a:1 b:2\nEnd",
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1e-7", suffix = ".lp",
        )
        assertTrue("o 1" in output.lines(), output)
    }

    @Test
    fun `a piecewise LP jump should admit either incident value at the breakpoint`() {
        val output = solveMip(
            lpSource("jump: y = PWL ( x ) : (0, 0) (1, 0) (1, 4) (2, 4)", "x = 1", maximize = "y"),
            "--exact", suffix = ".lp",
        )
        assertPrints(output, "s OPTIMUM FOUND", "o 4")
    }

    @Test
    fun `the LP PWL section should use its stated extrapolation slope`() {
        val output = solveMip(
            "Maximize\n y\nSubject To\nBounds\n x = 2\n" +
                "Pwl\n bounds: y = x 0.5 (3, 1) (3, 3) (5, 4) (5, 5) -1\nEnd",
            "--exact", suffix = ".lp",
        )
        assertPrints(output, "s OPTIMUM FOUND", "o 0.5")
    }

    @Test
    fun `a piecewise MPS graph should extrapolate along its last segment`() {
        val output = solveMip(
            "NAME EXTRAPOLATE\nROWS\n N OBJ\nCOLUMNS\n MIN OBJ 0\n Y OBJ 1\n Z OBJ 0\nBOUNDS\n FX BND MIN 3\n" +
                "GENCONS\n PWL GRAPH\n MIN Y\n  0 0\n  1 1\n  2 4\n MIN RESULT\n  Z\n  Y\n  6\nENDATA",
            "--exact",
        )
        assertPrints(output, "s OPTIMUM FOUND", "o 7", "v MIN=3 Y=7 Z=6")
    }

    @Test
    fun `relative tolerance should widen the value of an LP piecewise graph`() {
        val output = solveMip(
            "Maximize y\nSubject To\nBounds\n x = 1\nGenerals\n x\n" +
                "General Constraints\n y = PWL ( x ) : (0, 0) (2, 4)\nEnd",
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3", suffix = ".lp",
        )
        assertTrue("o 4" in output.lines(), output)
    }

    @Test
    fun `relative tolerance should admit a piecewise MPS segment near its endpoint`() {
        val output = solveMip(
            "NAME STEP\nOBJSENSE MAX\nROWS\n N OBJ\nCOLUMNS\n MARK0 'MARKER' 'INTORG'\n X OBJ 0\n" +
                " MARK1 'MARKER' 'INTEND'\n Y OBJ 1\nBOUNDS\n FX B X 5\n" +
                "GENCONS\n PWL GRAPH\n X Y\n  0 0\n  9 0\n  9 9\n  18 9\nENDATA",
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3",
        )
        assertTrue("v X=6 Y=18" in output.lines(), output)
    }

    private fun oneNorm(x: Int, y: Int): String =
        "NAME NORM\nOBJSENSE MAX\nROWS\n N OBJ\nCOLUMNS\n MARK0 'MARKER' 'INTORG'\n X OBJ 0\n Y OBJ 0\n" +
            " MARK1 'MARKER' 'INTEND'\n N OBJ 1\nBOUNDS\n FX B X $x\n FX B Y $y\n" +
            "GENCONS\n NORM 1\n  N\n  X\n  Y\nENDATA"
}
