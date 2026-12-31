package com.eignex.klause.cli
import com.eignex.klause.cli.mode.LinearSourceOutput
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CliModeMpsTest {

    @Test
    fun `a rounded MPS source row should be solved within tolerance`() {
        val out = solveSource(
            ".mps",
            """
            NAME ROUNDEDSOURCE
            ROWS
             N COST
             E R
            COLUMNS
             X COST 1 R 3.0000000000000001
            RHS
             RHS R 1
            ENDATA
            """.trimIndent(),
            "-e", "cp", "-p", "1",
        )

        assertPrints(out, "s OPTIMUM FOUND", "o 0.3333333333333333", "v X=0.3333333333333333")
        assertPrints(out, "c optimizationStatus=attained-optimum")
    }

    @Test
    fun `an MPS objective with a continuous contribution should be reported whole`() {
        val output = LinearSourceOutput()

        val out = captureStdout { output.onSolution("v x=60.0", objective = 0L, continuousObjective = 60.0) }

        assertTrue("o 60" in out, out)
        assertTrue("o 0" !in out, "the discrete part alone must not be reported: $out")
    }

    @Test
    fun `open MPS search should optimize when bound closure is disabled`() {
        val mps = sourceFile(
            ".mps",
            "NAME          T\nROWS\n N  COST\n L  R1\nCOLUMNS\n" +
                "    MARKER                 'MARKER'                 'INTORG'\n" +
                "    x  COST  -1.0   R1  1.0\n" +
                "    MARKER                 'MARKER'                 'INTEND'\n" +
                "RHS\n    RHS  R1  5.0\nBOUNDS\n LI BND  x  0\nENDATA\n",
        )

        for (exact in listOf(false, true)) {
            val policy = if (exact) arrayOf("--exact") else emptyArray()
            val flags = arrayOf("-s", "-e", "cp", "-p", "1", "-t", "10000")
            val kept = acceptedCli(*flags, *policy, mps.absolutePath)
            val declined = acceptedCli(*flags, "--param", "open-bound-proof=false", *policy, mps.absolutePath)

            assertPrints(kept, "s OPTIMUM FOUND", "o -5", "v x=5")
            assertTrue("c frontendRoutingOutcome=open" in declined.lines(), declined)
            val backend = if (exact) "linear-authority" else "numerical-linear"
            assertPrints(declined, "c reportedBackend=$backend", "s OPTIMUM FOUND", "o -5", "v x=5")
            assertFalse("cancelled" in declined, declined)
        }
    }
}
