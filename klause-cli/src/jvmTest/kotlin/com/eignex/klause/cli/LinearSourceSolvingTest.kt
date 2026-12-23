package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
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
        val source = File.createTempFile("linear-source-solving", ".mps").apply {
            writeText(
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
            deleteOnExit()
        }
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
        val points = mutableListOf<Pair<String, BigFraction>>()
        var completed: Verdict? = null
        var retained: SourceExecutionResult? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                points += rendered to assertIs<SourceValue.Rational>(objective).value
                return true
            }
            override fun onLinearSourceResult(result: SourceExecutionResult) {
                retained = result
            }
            override fun onComplete(verdict: Verdict) {
                completed = verdict
            }
        }

        SolveCore.solve(solvable, context, output)

        assertEquals(listOf("v n=3" to (BigFraction.ofLong(11) * BigFraction.ofLong(5).reciprocal())), points)
        if (engine in setOf("fixed", "cp", "mixed")) {
            assertEquals(Verdict.OPTIMAL, completed)
        } else {
            assertTrue(completed == Verdict.OPTIMAL || completed == Verdict.BEST_FOUND)
        }
        assertSame(solvable.sourceInvocation?.source?.originalSource, retained?.linearSource?.source)
        assertSame(solvable.sourceInvocation, retained?.invocation)
    }
}
