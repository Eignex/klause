package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertTrue

class MpsQuadraticModeTest {
    @Test
    fun `a triangular objective uses a half multiplier on the diagonal`() {
        val output = solveMip(triangularObjective, "--exact")

        assertPrints(output, "s OPTIMUM FOUND", "o -4", "v X=2")
    }

    @Test
    fun `a decimal quadratic objective should keep its numerical optimum`() {
        val output = solveMip(
            """
            NAME QP
            ROWS
             N OBJ
             G LOW
            COLUMNS
                X OBJ 0.1 LOW 1
                Y OBJ 0.3 LOW 1
            RHS
                RHS LOW 0.7
            BOUNDS
             UP B X 4
             UP B Y 4
            QUADOBJ
                X X 0.2
                Y Y 0.6
            ENDATA
            """.trimIndent(),
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
    }

    @Test
    fun `triangular and symmetric matrices should add to the same objective`() {
        val output = solveMip(combinedObjective)

        assertPrints(output, "s OPTIMUM FOUND", "o 8", "v X=1 Y=2")
    }

    @Test
    fun `a fixed quadratic objective should finish within the exact work allowance`() {
        val output = solveMip(combinedObjective, "--exact", "--param", "nra-work-limit=10000")

        assertPrints(output, "s OPTIMUM FOUND", "o 8", "v X=1 Y=2")
    }

    @Test
    fun `numerical matrix addition should preserve cancellation across sections`() {
        val output = solveMip(
            """
            NAME QP
            ROWS
             N OBJ
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X OBJ 0
                MARK1 'MARKER' 'INTEND'
            BOUNDS
             FX B X 1
            QUADOBJ
                X X -10000000000000000
            QMATRIX
                X X 10000000000000000
                X X 1
            ENDATA
            """.trimIndent(),
        )

        assertTrue("o 0.5" in output.lines(), output)
    }

    @Test
    fun `a quadratic constraint adds both matrix entries to the linear row`() {
        val output = solveMip(
            """
            NAME QC
            OBJSENSE MAX
            ROWS
             N OBJ
             L CAP
            COLUMNS
                X OBJ 1 CAP 1
                Y OBJ 0
            RHS
                R CAP 10
            BOUNDS
             UP B X 10
             FX B Y 2
            QCMATRIX CAP
                X Y 1
                Y X 1
            ENDATA
            """.trimIndent(),
            "--exact",
        )

        assertPrints(output, "s OPTIMUM FOUND", "o 2", "v X=2 Y=2")
    }

    @Test
    fun `quadratic constraint coefficients should respect the source magnitude threshold`() {
        val output = solveMip(
            """
            NAME QC
            OBJSENSE MAX
            ROWS
             N OBJ
             L CAP
            COLUMNS
                X OBJ 1
            RHS
                R CAP 1
            BOUNDS
             UP B X 2
            QCMATRIX CAP
                X X 1
            ENDATA
            """.trimIndent(),
            "--exact", "--source-small-coefficient", "1",
        )

        assertPrints(output, "s OPTIMUM FOUND", "o 2")
    }

    @Test
    fun `a numerical quadratic objective should publish the original value`() {
        val output = solveMip(
            """
            NAME QP
            ROWS
             N OBJ
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X OBJ -4
                MARK1 'MARKER' 'INTEND'
            BOUNDS
             UP B X 4
            QMATRIX
                X X 2
            ENDATA
            """.trimIndent(),
            suffix = ".qps",
        )

        assertPrints(output, "s OPTIMUM FOUND", "o -4", "v X=2")
    }

    @Test
    fun `a numerical quadratic row should use the original activity for relative tolerance`() {
        val output = solveMip(
            fixedSquareRow(capacity = "3.75"),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/16",
        )

        assertTrue("v X=2" in output.lines(), output)
    }

    @Test
    fun `a quadratic row outside its absolute tolerance should be infeasible`() {
        val output = solveMip(fixedSquareRow(capacity = "3.25"), "--source-absolute-tolerance", "1/2")

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a relative band should keep a guarded quadratic source row inactive at another integer value`() {
        val output = solveMip(
            """
            NAME GUARDED_QP
            ROWS
             N OBJ
             G GUARDED
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X OBJ -4 GUARDED 1
                T GUARDED 0
                MARK1 'MARKER' 'INTEND'
            RHS
                R GUARDED 3
            BOUNDS
             FX B X 2
             FX B T 2
            INDICATORS
                IF GUARDED T 1
            QUADOBJ
                X X 2
            ENDATA
            """.trimIndent(),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/16",
        )

        assertTrue("v X=2 T=2" in output.lines(), output)
    }

    @Test
    fun `a stopped numerical spatial solve should withhold a quadratic verdict`() {
        val output = solveMip(triangularObjective, "--param", "nra-work-limit=0")

        assertTrue("s UNKNOWN" in output.lines(), output)
    }

    @Test
    fun `a pinned numerical quadratic indicator should enforce its active real row`() {
        val output = solveMip(
            """
            NAME GUARDED_QC
            ROWS
             L GUARDED
             L CAP
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X CAP 0
                T CAP 0
                MARK1 'MARKER' 'INTEND'
                Y GUARDED 1
            RHS
                R GUARDED 1 CAP 4
            BOUNDS
             FX B X 2
             FX B T 1
             FX B Y 2
            INDICATORS
                IF GUARDED T 1
            QCMATRIX CAP
                X X 1
            ENDATA
            """.trimIndent(),
            "--param", "nra-work-limit=100000",
        )

        assertTrue("s UNSATISFIABLE" in output.lines(), output)
    }

    @Test
    fun `a numerical quadratic optimum should be proved on the source rows`() {
        val output = solveMip(
            """
            NAME QP_SOURCE_BOUND
            ROWS
             N OBJ
            COLUMNS
                X OBJ -4
            BOUNDS
             LO B X 3
             UP B X 5
            QUADOBJ
                X X 2
            ENDATA
            """.trimIndent(),
            "--source-absolute-tolerance", "0.5", "--source-relative-tolerance", "0",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = reportedObjective(output)
        assertTrue(kotlin.math.abs(objective - (-3.0)) < 1e-4, output)
    }

    @Test
    fun `a numerical quadratic LP with a linear recession ray should report unbounded`() {
        val output = solveMip(
            """
            Minimize
                obj: - x + [ y^2 ] / 2
            Subject To
            Bounds
                0 <= x
                -1 <= y <= 1
            End
            """.trimIndent(),
            "--param", "node-limit=50",
            suffix = ".lp",
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical concave quadratic LP should report unbounded along a coupled ray`() {
        val output = solveMip(
            """
            Minimize
                obj: [ - 2 x^2 ] / 2
            Subject To
                c1: x - y = 0
            Bounds
                0 <= x
                0 <= y
            End
            """.trimIndent(),
            "--param", "node-limit=50",
            suffix = ".lp",
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical indefinite bilinear LP should report unbounded`() {
        val output = solveMip(
            """
            Minimize
                obj: [ 2 x * y ] / 2
            Subject To
            Bounds
                0 <= x
                -inf <= y <= 0
            End
            """.trimIndent(),
            "--param", "node-limit=50",
            suffix = ".lp",
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical concave MIQP should report unbounded`() {
        val output = solveMip(
            """
            Minimize
                obj: z + [ - 2 x^2 ] / 2
            Subject To
                c1: x - z >= 0
            Bounds
                0 <= x
                1 <= z <= 3
            Generals
                z
            End
            """.trimIndent(),
            "--param", "node-limit=50",
            suffix = ".lp",
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical quadratic LP with a quadratic bound blocking recession should stay bounded`() {
        val output = solveMip(
            """
            Minimize
                obj: - x
            Subject To
                q1: [ x^2 ] <= 4
            Bounds
                0 <= x
            End
            """.trimIndent(),
            "--param", "node-limit=200",
            suffix = ".lp",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        val objective = reportedObjective(output)
        assertTrue(kotlin.math.abs(objective - (-2.0)) < 1e-3, output)
    }

    @Test
    fun `a numerical concave quadratic LP with a general polynomial function should report unbounded`() {
        val output = solveMip(
            """
            Minimize
                obj: [ - 2 x^2 ] / 2
            Subject To
                c1: x - y = 0
                c2: p = 1
            Bounds
                0 <= x
                0 <= y
                z = 0
            General Constraints
                curve: p = POLY ( 2 z ^ 2 + 1 )
            End
            """.trimIndent(),
            "--param", "node-limit=50",
            suffix = ".lp",
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    @Test
    fun `a numerical concave quadratic LP should find a coupled ray past sixteen blocked targets`() {
        val blockedSquares = (0 until 18).joinToString(" ") { "- 2 a$it^2" }
        val blockedRows = (0 until 18).joinToString("\n") { "                q$it: [ a$it^2 ] <= 1" }
        val blockedBounds = (0 until 18).joinToString("\n") { "                0 <= a$it" }
        val output = solveMip(
            """
            Minimize
                obj: [ $blockedSquares - 2 x^2 ] / 2
            Subject To
            $blockedRows
                c_xy: x - y = 0
            Bounds
            $blockedBounds
                0 <= x
                0 <= y
            End
            """.trimIndent(),
            "--param", "node-limit=50",
            suffix = ".lp",
        )

        assertTrue("s UNBOUNDED" in output.lines(), output)
    }

    private val combinedObjective = """
        NAME QP
        ROWS
         N OBJ
        COLUMNS
            MARK0 'MARKER' 'INTORG'
            X OBJ 1
            Y OBJ -2
            MARK1 'MARKER' 'INTEND'
        BOUNDS
         FX B X 1
         FX B Y 2
        QUADOBJ
            X X 2
            Y X -1
        QMATRIX
            X X 4
            X Y 3
            Y X 3
            Y Y 2
        ENDATA
    """.trimIndent()

    private val triangularObjective = """
        NAME QP
        ROWS
         N OBJ
        COLUMNS
            X OBJ -4
        BOUNDS
         UP B X 4
        QUADOBJ
            X X 2
        ENDATA
    """.trimIndent()

    private fun fixedSquareRow(capacity: String): String = """
        NAME QC
        ROWS
         L CAP
        COLUMNS
            MARK0 'MARKER' 'INTORG'
            X CAP 0
            MARK1 'MARKER' 'INTEND'
        RHS
            R CAP $capacity
        BOUNDS
         FX B X 2
        QCMATRIX CAP
            X X 1
        ENDATA
    """.trimIndent()
}
