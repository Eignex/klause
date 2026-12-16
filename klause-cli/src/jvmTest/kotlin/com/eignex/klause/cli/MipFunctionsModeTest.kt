package com.eignex.klause.cli

import java.io.File
import kotlin.math.abs
import kotlin.math.exp
import kotlin.math.ln
import kotlin.math.ln1p
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MipFunctionsModeTest {
    @Test
    fun `a numerical LP sine should reach an interior maximum`() {
        val output = solveNumerical(
            ".lp",
            """
            Maximize
                y
            Subject To
            Bounds
                -2 <= x <= 2
                y free
            General Constraints
                y = SIN ( x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - 1.0) < 0.0001, output)
    }

    @Test
    fun `a numerical MPS tangent should retain its negative branch`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME TANGENT
            ROWS
             N OBJ
            COLUMNS
             X OBJ 0
             Y OBJ 1
            BOUNDS
             FX B X 2
             FR B Y
            GENCONS
             TAN CURVE
                X Y
            ENDATA
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - kotlin.math.tan(2.0)) < 0.0001, output)
    }

    @Test
    fun `a decreasing logarithm should bound the objective on an open positive argument band`() {
        val output = solveNumerical(
            ".lp",
            """
            Minimize
                y
            Subject To
            Bounds
                x = 0
                y free
            General Constraints
                y = LOG_0.5 ( x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - ln(1e-7) / ln(0.5)) < 0.0001, output)
    }

    @Test
    fun `a numerical LP logistic should optimize across zero in source units`() {
        val output = solveNumerical(
            ".lp",
            """
            Maximize
                y
            Subject To
            Bounds
                -2 <= x <= 2
                y free
            General Constraints
                y = LOGISTIC ( x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=500000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - 1.0 / (1.0 + exp(-2.0))) < 0.0001, output)
    }

    @Test
    fun `a numerical MPS logistic should accept zero in the negative tail`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME LOGISTIC
            ROWS
             N OBJ
            COLUMNS
             X OBJ 0
             Y OBJ 0
            BOUNDS
             FX B X -1000
             FX B Y 0
            GENCONS
             LOGISTIC CURVE
                X Y
            ENDATA
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue(output.lines().any { it.startsWith("v ") && " Y=0" in it }, output)
    }

    @Test
    fun `a numerical MPS logistic should prove an improving positive tail`() {
        val output = solveNumerical(".mps", logisticArgument("FR B X"), "--param", "nra-work-limit=100000")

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
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a finite argument bound should cap a numerical logistic tail`() {
        val output = solveNumerical(
            ".mps", logisticArgument("LO B X 17", "UP B X 20"), "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a fixed interior logistic result should exclude a positive tail`() {
        val output = solveNumerical(
            ".mps", logisticArgument("FR B X", result = "0.9"), "--param", "nra-work-limit=100000",
        )

        assertTrue("s SATISFIABLE" in output.lines() || "s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a numerical logistic tail should withhold its verdict when work is exhausted`() {
        val output = solveNumerical(".mps", logisticArgument("FR B X"), "--param", "nra-work-limit=0")

        assertTrue("s UNKNOWN" in output.lines(), output)
    }

    @Test
    fun `a numerical LP exponential with a stated base should optimize in source units`() {
        val output = solveNumerical(
            ".lp",
            """
            Maximize
                y
            Subject To
            Bounds
                1 <= x <= 2
                y free
            General Constraints
                y = EXPA ( 2 ^ x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - 4.0) < 0.0001, output)
    }

    @Test
    fun `a numerical LP exponential with base one should leave its argument free`() {
        val output = solveNumerical(
            ".lp",
            """
            Maximize
                x
            Subject To
            Bounds
                x free
                y = 1
            General Constraints
                y = EXPA ( 1 ^ x )
            End
            """.trimIndent(),
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical LP exponential should preserve a base close to one`() {
        val output = solveNumerical(
            ".lp",
            """
            Maximize
                y
            Subject To
            Bounds
                x = 4503599627370496
                y free
            General Constraints
                y = EXPA ( 1.0000000000000002 ^ x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - exp(4503599627370496.0 * ln1p(2e-16))) < 0.0001, output)
    }

    @Test
    fun `a numerical MPS logarithm with a decreasing base should bound an open argument`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME LOGARITHM
            ROWS
             N OBJ
            COLUMNS
                X OBJ 1
                Y OBJ 0
            BOUNDS
             FR B X
             FX B Y -2
            GENCONS
             LOGA CURVE
                X Y
                0.5
            ENDATA
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - 4.0) < 0.0001, output)
    }

    @Test
    fun `a numerical LP exponential should compose with a real zero norm`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 0
                n = 0
                y = 1
            General Constraints
                n = NORM ( 0 ) ( x )
                y = EXP ( x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical MPS exponential should bound an open argument from the result`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME EXPONENTIAL
            ROWS
             N OBJ
            COLUMNS
                X OBJ 1
                Y OBJ 0
            BOUNDS
             FR B X
             FX B Y 2
            GENCONS
             EXP CURVE
                X Y
            ENDATA
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a numerical exponential should prove a gap for an interior optimum`() {
        val output = solveNumerical(
            ".lp",
            """
            Maximize
                2 x - y
            Subject To
            Bounds
                0 <= x <= 2
                y free
            General Constraints
                y = EXP ( x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - (2.0 * ln(2.0) - 2.0)) < 0.0001, output)
    }

    @Test
    fun `a numerical exponential should accept zero within absolute tolerance`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x free
                y = 0
            General Constraints
                y = EXP ( x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical exponential should refute equal arguments and results`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
                x - y = 0
            General Constraints
                y = EXP ( x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical LP logarithm should bound a variable input objective`() {
        val output = solveNumerical(
            ".lp",
            """
            Minimize
                y
            Subject To
            Bounds
                0.25 <= x <= 0.5
                y free
            General Constraints
                y = LOG ( x )
            End
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(abs(objective - ln(0.25)) < 0.0001, output)
    }

    @Test
    fun `a numerical MPS logarithm should recover an open argument from the result`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME LOGARITHM
            ROWS
             N OBJ
            COLUMNS
                X OBJ 1
                Y OBJ 0
            BOUNDS
             FR B X
             FX B Y -1
            GENCONS
             LOG CURVE
                X Y
            ENDATA
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `a numerical MPS logarithm should refute a nonpositive argument band`() {
        val output = solveNumerical(
            ".mps",
            """
            NAME LOGARITHM
            ROWS
             N OBJ
            COLUMNS
                X OBJ 0
                Y OBJ 0
            BOUNDS
             FX B X -1
             FR B Y
            GENCONS
             LOG CURVE
                X Y
            ENDATA
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `the LP polynomial should evaluate over the original operand`() {
        val file = File.createTempFile("klause-function", ".lp").apply {
            writeText(
                """
                Subject To
                    y = 9
                Bounds
                    x = 2
                General Constraints
                    curve: ( FuncNonlinear=1 ) y = POLY ( 2 x ^ 2 + 1 )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v y=9 x=2" in output.lines(), output)
    }

    @Test
    fun `the LP negative power should admit an arbitrarily small positive base`() {
        val file = File.createTempFile("klause-function", ".lp").apply {
            writeText(
                """
                Subject To
                    y = 100000000000
                Bounds
                    x = 0.00000000001
                General Constraints
                    y = POW ( x ^ -1 )
                End
                """.trimIndent(),
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `the numerical LP polynomial should accept relative slack on its evaluated result`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 2
                y = 9
            General Constraints
                curve: y = POLY ( x ^ 3 )
            Generals
                x y
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/16",
            "--param", "nra-work-limit=100000",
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
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 18" in output.lines(), output)
    }

    @Test
    fun `a numerical LP Euclidean norm should take slack in result units`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 3
                y = -4
                n = 6
            General Constraints
                n = NORM ( 2 ) ( x, y )
            Generals
                x y n
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/11",
            "--param", "nra-work-limit=100000",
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
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("v X=1 Y=1 N=1" in output.lines(), output)
    }

    @Test
    fun `a numerical LP norm should recover a point inside narrow source bands`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 1
                y = -1
                n = 1.414214
            General Constraints
                n = NORM ( 2 ) ( x, y )
            Generals
                x y
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0.000001",
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical LP zero norm should count a negative real coordinate`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                -0.25 <= x <= -0.125
                n = 1
            General Constraints
                n = NORM ( 0 ) ( x )
            Generals
                n
            End
            """.trimIndent(),
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical LP zero norm should admit a nonzero within bound tolerance`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
                guard: b = 1 -> y = 1
            Bounds
                x = 0
                y = 1
                n = 1
                b = 1
            General Constraints
                n = NORM ( 0 ) ( x )
            Generals
                n
            Binaries
                b
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
        val witness = output.lineSequence().first { it.startsWith("v ") }
        val x = witness.substringAfter("x=").substringBefore(' ').toDouble()
        assertTrue(x != 0.0 && x in -0.125..0.125 && "n=1" in witness, output)
    }

    @Test
    fun `a numerical zero norm should combine declaration slack with a relative count band`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 0
                n = 0.6875
            General Constraints
                n = NORM ( 0 ) ( x )
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0.125",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
        val witness = output.lineSequence().first { it.startsWith("v ") }
        val x = witness.substringAfter("x=").substringBefore(' ').toDouble()
        val result = witness.substringAfter("n=").substringBefore(' ').toDouble()
        assertTrue(x != 0.0 && x in -0.125..0.125 && result in 7.0 / 9.0..0.8125, output)
    }

    @Test
    fun `a numerical zero norm should count a nonzero within a row band`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
                pin: x = 0
            Bounds
                -1 <= x <= 1
                n = 0.6875
            General Constraints
                n = NORM ( 0 ) ( x )
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0.125",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical zero norm should admit zero within the operand bounds`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 0.0625
                n = 0
            General Constraints
                n = NORM ( 0 ) ( x )
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0.125",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical zero norm should count an integer admitted by declaration slack`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 0
                n = 3
            General Constraints
                n = NORM ( 0 ) ( x )
            Generals
                x
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "1.125", "--source-relative-tolerance", "0.125",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical zero norm should widen its result bounds with a stable operand sign`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 1
                n = 0.6875
            General Constraints
                n = NORM ( 0 ) ( x )
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0.125",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `an inward zero norm witness should use its recomputed objective for gap closure`() {
        val output = solveNumerical(
            ".lp",
            """
            Minimize
                obj: x
            Subject To
            Bounds
                -0.25 <= x <= -0.125
                n = 1
            General Constraints
                n = NORM ( 0 ) ( x )
            Generals
                n
            End
            """.trimIndent(),
            "--source-absolute-optimality-tolerance", "0", "--source-relative-optimality-tolerance", "0",
        )

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue(output.lineSequence().none { it.startsWith("c workingModelOptimizationStatus=") }, output)
    }

    @Test
    fun `an integer zero norm should retain the local search route`() {
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                -1 <= x <= 1
                n = 0
            General Constraints
                n = NORM ( 0 ) ( x )
            Generals
                x n
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0.125", "--source-relative-tolerance", "0",
            engine = "ls",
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
        val output = solveNumerical(
            ".lp",
            """
            Subject To
            Bounds
                x = 0
                n = 1
            General Constraints
                n = NORM ( 0 ) ( x )
            Generals
                x n
            End
            """.trimIndent(),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/16",
        )

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `MPS function composition should retain quadratic optimization in source units`() {
        val file = File.createTempFile("klause-function", ".mps").apply {
            writeText(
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
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 17" in output.lines(), output)
        assertTrue("v X=2 Y=2" in output.lines(), output)
    }

    @Test
    fun `an MPS exponential should share its arguments with ordinary rows`() {
        val file = File.createTempFile("klause-function", ".mps").apply {
            writeText(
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
            )
            deleteOnExit()
        }

        val output = captureStdout {
            assertEquals(0, runCli(arrayOf("--exact", "-p", "1", "-e", "cp", file.absolutePath)))
        }

        assertTrue("s SATISFIABLE" in output.lines(), output)
        assertTrue("v X=0 Y=1" in output.lines(), output)
    }

    private fun logisticArgument(vararg bounds: String, result: String = "1"): String = """
        |NAME LOGTAIL
        |OBJSENSE
        | MAX
        |ROWS
        | N OBJ
        |COLUMNS
        | X OBJ 1
        | Y OBJ 0
        |BOUNDS
        | ${bounds.joinToString("\n| ")}
        | FX B Y $result
        |GENCONS
        | LOGISTIC CURVE
        |    X Y
        |ENDATA
    """.trimMargin()

    private fun solveNumerical(suffix: String, text: String, vararg args: String, engine: String = "cp"): String {
        val file = File.createTempFile("klause-function", suffix).apply {
            writeText(text)
            deleteOnExit()
        }
        return captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", engine, "--param", "node-limit=100",
                *args, file.absolutePath)))
        }
    }
}
