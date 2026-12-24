package com.eignex.klause.cli

import kotlin.math.abs
import kotlin.math.exp
import kotlin.math.ln
import kotlin.math.ln1p
import kotlin.test.Test
import kotlin.test.assertTrue

class MipFunctionsModeTest {
    private val functionWork = arrayOf("--param", "nra-work-limit=100000")

    @Test
    fun `an exact MPS function should keep its indicator with a quadratic objective`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME FUNCTION
            ROWS
             N OBJ
             L CAP
            COLUMNS
             B OBJ 1
             X CAP 1
             Y OBJ 0
            RHS
             RHS0 CAP -1
            BOUNDS
             BV BND B
             FX BND X 0
            INDICATORS
             IF CAP B 0
            GENCONS
             SIN CURVE
                X Y
            QUADOBJ
                X X 2
            ENDATA
            """.trimIndent(),
            "--exact",
        )

        assertTrue("o 1" in output.lines(), output)
        assertTrue("v B=1 X=0 Y=0" in output.lines(), output)
    }

    @Test
    fun `a numerical LP sine should reach an interior maximum`() {
        val output = solveLp(lpSource("y = SIN ( x )", "-2 <= x <= 2", "y free", maximize = "y"), *functionWork)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - 1.0) < 0.0001, output)
    }

    @Test
    fun `a numerical MPS tangent should retain its negative branch`() {
        val output = solveNumerical(
            ".mps",
            curveSource("TANGENT", "TAN", 0 to 1, "FX B X 2" to "FR B Y"),
            *functionWork,
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - kotlin.math.tan(2.0)) < 0.0001, output)
    }

    @Test
    fun `a decreasing logarithm should refute a fixed zero argument on the source rows`() {
        val output = solveLp(lpSource("y = LOG_0.5 ( x )", "x = 0", "y free", minimize = "y"), *functionWork)

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a decreasing logarithm should bound the objective on a positive source interval`() {
        val output = solveLp(
            lpSource("y = LOG_0.5 ( x )", "0.25 <= x <= 0.5", "y free", minimize = "y"),
            "--source-absolute-tolerance", "0.25", "--source-relative-tolerance", "0", *functionWork,
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - 1.0) < 0.0001, output)
    }

    @Test
    fun `a numerical LP logistic should optimize across zero in source units`() {
        val output = solveLp(
            lpSource("y = LOGISTIC ( x )", "-2 <= x <= 2", "y free", maximize = "y"),
            "--param", "nra-work-limit=500000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - 1.0 / (1.0 + exp(-2.0))) < 0.0001, output)
    }

    @Test
    fun `a numerical MPS logistic should accept zero in the negative tail`() {
        val output = solveNumerical(
            ".mps",
            curveSource("LOGISTIC", "LOGISTIC", 0 to 0, "FX B X -1000" to "FX B Y 0"),
            *functionWork,
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(output.lines().any { it.startsWith("v ") && " Y=0" in it }, output)
    }

    @Test
    fun `a numerical MPS logistic should prove an improving positive tail`() {
        val output = solveNumerical(
            ".mps",
            curveSource("LOGTAIL", "LOGISTIC", 1 to 0, "FR B X" to "FX B Y 1", maximize = true),
            *functionWork,
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical MPS logistic ray should preserve an affine link in source units`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME LINKTAIL
            OBJSENSE
             MAX
            ROWS
             N OBJ
             E LINK
            COLUMNS
             X LINK 1
             Y OBJ 0
             Z LINK -1 OBJ 1
            BOUNDS
             LO B X 17
             FX B Y 1
             FR B Z
            GENCONS
             LOGISTIC CURVE
                X Y
            ENDATA
            """.trimIndent(),
            *functionWork,
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical LP exponential with a stated base should optimize in source units`() {
        val output = solveLp(lpSource("y = EXPA ( 2 ^ x )", "1 <= x <= 2", "y free", maximize = "y"), *functionWork)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - 4.0) < 0.0001, output)
    }

    @Test
    fun `a numerical LP exponential with base one should leave its argument free`() {
        val output = solveLp(lpSource("y = EXPA ( 1 ^ x )", "x free", "y = 1", maximize = "x"))

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical LP exponential should preserve a base close to one`() {
        val output = solveLp(
            lpSource("y = EXPA ( 1.0000000000000002 ^ x )", "x = 4503599627370496", "y free", maximize = "y"),
            *functionWork,
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - exp(4503599627370496.0 * ln1p(2e-16))) < 0.0001, output)
    }

    @Test
    fun `a numerical MPS logarithm with a decreasing base should bound an open argument`() {
        val output = solveNumerical(
            ".mps",
            curveSource("LOGARITHM", "LOGA", 1 to 0, "FR B X" to "FX B Y -2", parameter = "0.5"),
            *functionWork,
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - 4.0) < 0.0001, output)
    }

    @Test
    fun `a numerical LP exponential should compose with a real zero norm`() {
        val output = solveLp(lpSource("n = NORM ( 0 ) ( x )\ny = EXP ( x )", "x = 0", "n = 0", "y = 1"), *functionWork)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical exponential should prove a gap for an interior optimum`() {
        val output = solveLp(lpSource("y = EXP ( x )", "0 <= x <= 2", "y free", maximize = "2 x - y"), *functionWork)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - (2.0 * ln(2.0) - 2.0)) < 0.0001, output)
    }

    @Test
    fun `a numerical exponential should accept zero within absolute tolerance`() {
        val output = solveLp(lpSource("y = EXP ( x )", "x free", "y = 0"), *functionWork)

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical exponential should refute equal arguments and results`() {
        val output = solveLp(lpSource("y = EXP ( x )", row = "x - y = 0"), *functionWork)

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical LP logarithm should bound a variable input objective`() {
        val output = solveLp(lpSource("y = LOG ( x )", "0.25 <= x <= 0.5", "y free", minimize = "y"), *functionWork)

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - ln(0.25)) < 0.0001, output)
    }

    @Test
    fun `the LP polynomial should evaluate over the original operand`() {
        val output = solveMip(
            lpSource("curve: ( FuncNonlinear=1 ) y = POLY ( 2 x ^ 2 + 1 )", "x = 2", row = "y = 9"),
            "--exact", suffix = ".lp",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v y=9 x=2" in output.lines(), output)
    }

    @Test
    fun `the LP negative power should admit an arbitrarily small positive base`() {
        val output = solveMip(
            lpSource("y = POW ( x ^ -1 )", "x = 0.00000000001", row = "y = 100000000000"),
            "--exact", suffix = ".lp",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `the numerical LP polynomial should accept relative slack on its evaluated result`() {
        val output = solveLp(
            lpSource("curve: y = POLY ( x ^ 3 )", "x = 2", "y = 9", generals = "x y"),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/16", *functionWork,
        )

        assertTrue("v x=2 y=9" in output.lines(), output)
    }

    @Test
    fun `a numerical MPS integer power should compose with a quadratic objective`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME FUNCTION
            OBJSENSE MAX
            ROWS
             N OBJ
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X OBJ 3
                Y OBJ 1
                MARK1 'MARKER' 'INTEND'
            BOUNDS
             FX B X 2
             FX B Y 8
            GENCONS
             POW CUBE
                X Y
                3
            QUADOBJ
                X X 2
            ENDATA
            """.trimIndent(),
            *functionWork,
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 18" in output.lines(), output)
    }

    @Test
    fun `a numerical LP Euclidean norm should take slack in result units`() {
        val output = solveLp(
            lpSource("n = NORM ( 2 ) ( x, y )", "x = 3", "y = -4", "n = 6", generals = "x y n"),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/11", *functionWork,
        )

        assertTrue("v x=3 y=-4 n=6" in output.lines(), output)
    }

    @Test
    fun `a numerical MPS Euclidean norm should compose with a quadratic row`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME EUCLIDEAN
            ROWS
             N COST
             L CAP
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X COST 0
                Y COST 0
                N COST 1
                MARK1 'MARKER' 'INTEND'
            RHS
                B CAP 1
            BOUNDS
             FX B X 1
             FX B Y 1
             FX B N 1
            GENCONS
             NORM 2 LENGTH
              N
              X
              Y
            QCMATRIX CAP
               X X 1
            ENDATA
            """.trimIndent(),
            "--source-absolute-tolerance", "0.5",
            *functionWork,
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("v X=1 Y=1 N=1" in output.lines(), output)
    }

    @Test
    fun `a numerical LP norm should recover a point inside narrow source bands`() {
        val output = solveLp(
            lpSource("n = NORM ( 2 ) ( x, y )", "x = 1", "y = -1", "n = 1.414214", generals = "x y"),
            "--source-absolute-tolerance", "0.000001", *functionWork,
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical LP zero norm should count a negative real coordinate`() {
        val output = solveLp(lpSource("n = NORM ( 0 ) ( x )", "-0.25 <= x <= -0.125", "n = 1", generals = "n"))

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical LP zero norm should accept result slack without widening a fixed zero operand`() {
        val output = solveLp(
            lpSource(
                "n = NORM ( 0 ) ( x )", "x = 0", "y = 1", "n = 0.125", "b = 1",
                row = "guard: b = 1 -> y = 1", binaries = "b",
            ),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
        val witness = output.lineSequence().first { it.startsWith("v ") }
        assertTrue("x=0 " in witness && "n=0.125" in witness, output)
    }

    @Test
    fun `a numerical zero norm should accept relative result slack on a positive source operand`() {
        val output = solveLp(
            lpSource("n = NORM ( 0 ) ( x )", "0.25 <= x <= 0.5", "n = 0.875"),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "0.125",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical zero norm optimum should close on the source rows`() {
        val output = solveLp(
            lpSource("n = NORM ( 0 ) ( x )", "-0.25 <= x <= -0.125", "n = 1", minimize = "obj: x", generals = "n"),
            "--source-absolute-optimality-tolerance", "0", "--source-relative-optimality-tolerance", "0",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - (-0.25)) < 1e-9, output)
    }

    @Test
    fun `a scaled fractional objective over an integer zero norm should publish source units`() {
        val output = solveLp(
            lpSource(
                "n = NORM ( 0 ) ( x )", "0.25 <= x <= 0.5", "0 <= n <= 1", minimize = "obj: 0.5 n", generals = "n",
            ),
            "--source-absolute-optimality-tolerance", "0", "--source-relative-optimality-tolerance", "0",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(abs(reportedObjective(output) - 0.5) < 1e-9, output)
    }

    @Test
    fun `a real zero norm with an unrelated component should retain ranged indicator capture`() {
        val output = solveLp(
            lpSource("n = NORM ( 0 ) ( x )", "0.25 <= x <= 0.5", "n = 0.875", "0 <= z <= 2", row = "other: z = 1"),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0.125",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an integer zero norm should retain the local search route`() {
        val output = solveLp(
            lpSource("n = NORM ( 0 ) ( x )", "-1 <= x <= 1", "n = 0", generals = "x n"),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0", engine = "ls",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical MPS zero norm should compare relative slack with the count`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME ZEROCOUNT
            ROWS
             N COST
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X COST 0
                Y COST 0
                N COST 1
                MARK1 'MARKER' 'INTEND'
            BOUNDS
             FX B X -1
             FX B Y 0
             FX B N 2
            GENCONS
             NORM 0 COUNT
              N
              X
              Y
            ENDATA
            """.trimIndent(),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/3",
        )

        assertTrue("v X=-1 Y=0 N=2" in output.lines(), output)
    }

    @Test
    fun `a numerical LP zero norm should leave a zero coordinate uncounted`() {
        val output = solveLp(
            lpSource("n = NORM ( 0 ) ( x )", "x = 0", "n = 1", generals = "x n"),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/16",
        )

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `MPS function composition should retain quadratic optimization in source units`() {
        val output = solveMip(
            """
            NAME FUNCTION
            OBJSENSE MAX
            ROWS
             N OBJ
            COLUMNS
             X OBJ 3
             Y OBJ 1
            RHS
             RHS0 OBJ -5
            BOUNDS
             FX B X 2
            GENCONS
             POLY IDENTITY
                Options  0  0.01  0.001  -1  1
                X Y
                1 1
            QUADOBJ
                X X 2
            ENDATA
            """.trimIndent(),
            "--exact",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 17" in output.lines(), output)
        assertTrue("v X=2 Y=2" in output.lines(), output)
    }

    @Test
    fun `an MPS exponential should share its arguments with ordinary rows`() {
        val output = solveMip(
            """
            NAME FUNCTION
            ROWS
             E INPUT
             E RESULT
            COLUMNS
             X INPUT 1
             Y RESULT 1
            RHS
             RHS0 INPUT 0 RESULT 1
            GENCONS
             EXP EXAMPLE
                Options  0  0.01  0.001  -1  1
                X Y
            ENDATA
            """.trimIndent(),
            "--exact",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v X=0 Y=1" in output.lines(), output)
    }

    private fun curveSource(
        name: String,
        curve: String,
        costs: Pair<Int, Int>,
        bounds: Pair<String, String>,
        parameter: String = "",
        maximize: Boolean = false,
    ): String = """
        |NAME $name
        |${if (maximize) "OBJSENSE\n MAX" else ""}
        |ROWS
        | N OBJ
        |COLUMNS
        | X OBJ ${costs.first}
        | Y OBJ ${costs.second}
        |BOUNDS
        | ${bounds.first}
        | ${bounds.second}
        |GENCONS
        | $curve CURVE
        |    X Y
        |    $parameter
        |ENDATA
    """.trimMargin()

    private fun solveLp(text: String, vararg args: String, engine: String = "cp"): String =
        solveNumerical(".lp", text, *args, engine = engine)

    private fun solveNumerical(suffix: String, text: String, vararg args: String, engine: String = "cp"): String =
        solveMip(text, "--param", "node-limit=100", *args, suffix = suffix, engine = engine)
}
