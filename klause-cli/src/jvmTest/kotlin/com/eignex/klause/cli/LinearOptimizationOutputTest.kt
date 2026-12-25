package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.driver.exactSourceStatement
import com.eignex.klause.cli.driver.reportResult
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.time.TestTimeSource

@RunWith(Parameterized::class)
class LinearOptimizationOutputTest(
    private val execution: SourceExecutionResult,
    private val expected: String,
    private val exhausted: Boolean,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{1} budgetExhausted={2}")
        fun terminals(): List<Array<Any>> = listOf(
            Verdict.OPTIMAL to "(assert (>= x 0))",
            Verdict.UNSATISFIABLE to "(assert (>= x 0)) (assert (<= x (- 1)))",
            Verdict.UNBOUNDED to "",
        ).flatMap { (verdict, assertions) ->
            val execution = minimizeX(assertions)
            listOf(false, true).map { exhausted -> arrayOf(execution, verdict.name, exhausted) }
        }

        private fun minimizeX(assertions: String): SourceExecutionResult {
            val source = sourceFile(".smt2", "(declare-const x Real) $assertions (minimize x)")
            val context = RunContext(CliOptions(engine = "cp", parallel = 1, presolve = "off"))
            val solvable = SmtLibMode.newSession().load(source.absolutePath, context)
            val invocation = assertIs<SourceRendering.ExactSource>(solvable.rendering).invocation
            return SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))
        }
    }

    @Test
    fun `a late exhausted budget should preserve a completed linear verdict`() {
        val native = assertIs<NativeEvidence.Open>(execution.evidence).execution
        val linear = assertNotNull(assertIs<OpenTheoryExecution.Optimize>(native).result.linearResult)
        var retained: LinearOptimizationResult? = null
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onLinearResult(result: LinearOptimizationResult) {
                retained = result
            }
        }

        reportResult(
            exactSourceStatement(execution) { "point" }, output, ArithmeticPublication(output),
            clock = RunClock(TestTimeSource()),
        ) { exhausted }

        assertEquals(expected, output.verdict?.name)
        assertSame(linear, retained)
        assertEquals(exhausted, assertNotNull(output.verdictContext).budgetExhausted)
    }
}
