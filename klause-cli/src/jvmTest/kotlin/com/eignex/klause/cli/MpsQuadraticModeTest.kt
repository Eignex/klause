package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertTrue

class MpsQuadraticModeTest {
    @Test
    fun `a triangular objective uses a half multiplier on the diagonal`() {
        val output = solveMip(
            """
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
            """.trimIndent(),
            "--exact",
        )

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o -4" in output.lines(), output)
        assertTrue("v X=2" in output.lines(), output)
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

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 8" in output.lines(), output)
        assertTrue("v X=1 Y=2" in output.lines(), output)
    }

    @Test
    fun `a fixed quadratic objective should finish within the exact work allowance`() {
        val output = solveMip(combinedObjective, "--exact", "--param", "nra-work-limit=10000")

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 8" in output.lines(), output)
        assertTrue("v X=1 Y=2" in output.lines(), output)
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

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 2" in output.lines(), output)
        assertTrue("v X=2 Y=2" in output.lines(), output)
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

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o 2" in output.lines(), output)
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

        assertTrue("s OPTIMUM FOUND" in output.lines(), output)
        assertTrue("o -4" in output.lines(), output)
        assertTrue("v X=2" in output.lines(), output)
    }

    @Test
    fun `a numerical quadratic row should use the original activity for relative tolerance`() {
        val output = solveMip(
            """
            NAME QC
            ROWS
             L CAP
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X CAP 0
                MARK1 'MARKER' 'INTEND'
            RHS
                R CAP 3.75
            BOUNDS
             FX B X 2
            QCMATRIX CAP
                X X 1
            ENDATA
            """.trimIndent(),
            "--source-absolute-tolerance", "0", "--source-relative-tolerance", "1/16",
        )

        assertTrue("v X=2" in output.lines(), output)
    }

    @Test
    fun `a quadratic row outside its absolute tolerance should be infeasible`() {
        val output = solveMip(
            """
            NAME QC
            ROWS
             L CAP
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X CAP 0
                MARK1 'MARKER' 'INTEND'
            RHS
                R CAP 3.25
            BOUNDS
             FX B X 2
            QCMATRIX CAP
                X X 1
            ENDATA
            """.trimIndent(),
            "--source-absolute-tolerance", "1/2",
        )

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
        val output = solveMip(
            """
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
            """.trimIndent(),
            "--param", "nra-work-limit=0",
        )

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
        val objective = output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
        assertTrue(kotlin.math.abs(objective - (-3.0)) < 1e-4, output)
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
}
