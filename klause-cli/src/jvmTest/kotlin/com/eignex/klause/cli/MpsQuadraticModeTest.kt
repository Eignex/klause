package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MpsQuadraticModeTest {
    @Test
    fun `a triangular objective uses a half multiplier on the diagonal`() {
        val output = solve(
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
    fun `a quadratic constraint adds both matrix entries to the linear row`() {
        val output = solve(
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
        val output = solve(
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
    fun `a numerical quadratic instance can decline without an exact solve`() {
        val output = solve(
            """
            NAME QP
            ROWS
             N OBJ
            COLUMNS
                X OBJ -4
            BOUNDS
             UP B X 4
            QMATRIX
                X X 2
            ENDATA
            """.trimIndent(),
        )

        assertTrue("s UNKNOWN" in output.lines(), output)
    }

    private fun solve(text: String, vararg args: String): String {
        val file = File.createTempFile("klause-quadratic", ".mps").apply {
            writeText(text)
            deleteOnExit()
        }
        return captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", "-e", "cp", *args, file.absolutePath)))
        }
    }
}
