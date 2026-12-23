package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class LinearSourceSolvingTest(private val engine: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<String> = listOf("fixed", "cp", "mixed", "ls", "alns")
    }

    @Test
    fun `finite affine maximization should publish original fractional units`() {
        val source = sourceFile(
            ".mps",
            """
            OBJSENSE
             MAX
            ROWS
             N COST
            COLUMNS
             M0 'MARKER' 'INTORG'
             n COST 0.7
             M1 'MARKER' 'INTEND'
            RHS
             RHS COST -0.1
            BOUNDS
             FX B n 3
            ENDATA
            """.trimIndent(),
        )
        val context = RunContext(
            CliOptions(
                engine = this@LinearSourceSolvingTest.engine,
                exact = true,
                parallel = 1,
                randomSeed = 17L,
                engineParams = listOf("node-limit=32"),
            ),
        )
        val solvable = MpsMode.newSession().load(source.absolutePath, context)
        val output = RecordingOutput(SmtLibOutput())

        SolveCore.solve(solvable, context, output)

        assertEquals(listOf("v n=3" to (BigFraction.ofLong(11) * BigFraction.ofLong(5).reciprocal())),
            output.rationalIncumbents)
        if (engine in setOf("fixed", "cp", "mixed")) {
            assertEquals(Verdict.OPTIMAL, output.verdict)
        } else {
            assertTrue(output.verdict == Verdict.OPTIMAL || output.verdict == Verdict.BEST_FOUND)
        }
        assertSame(solvable.sourceInvocation?.source?.originalSource, output.sourceResult?.linearSource?.source)
        assertSame(solvable.sourceInvocation, output.sourceResult?.invocation)
    }
}
