package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MODES
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

// One small satisfiable source of each format, by file extension. A test reads them from standard input to move time
// while it does. NL is binary and refuses that, and SmtLibSessionCliTest covers the sessions of SMT-LIB.
internal val formatSources: Map<String, String> = mapOf(
    "cnf" to "p cnf 1 1\n1 0\n",
    "opb" to "+1 x1 +1 x2 >= 1 ;\n",
    "wcnf" to "h 1 2 0\n3 -1 0\n",
    "fzn" to "var 1..3: x :: output_var; constraint int_le(2, x); solve minimize x;",
    "xml" to """<instance type="CSP"><variables><var id="a"> 1..3 </var><var id="b"> 1..3 </var></variables>
        <constraints><allDifferent> a b </allDifferent></constraints></instance>""",
    "mps" to """
        ROWS
         N COST
         G R
        COLUMNS
         x COST 1 R 1
        RHS
         RHS R 2
        ENDATA
    """.trimIndent(),
    "lp" to """
        Minimize
         obj: x
        Subject To
         c: x >= 2
        End
    """.trimIndent(),
)

@RunWith(Parameterized::class)
class RunTimeLimitTest(private val extension: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun extensions(): List<String> = formatSources.keys.toList()
    }

    @Test
    fun `a time limit that passes while the source is read should end the run as unknown by timeout`() {
        val time = TestTimeSource()
        val context = RunContext(
            CliOptions(engine = "cp", parallel = 1, timeLimitMs = 10L), clock = RunClock(time),
            presolveTimeCancellationOverride = ExecutionControl.Never,
        )
        var points = 0
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
                points++
            }
        }
        val session = MODES.first { extension in it.extensions }.newSession()

        val solvable = withStdin(formatSources.getValue(extension), onRead = { time += 20.milliseconds }) {
            session.load("-", context)
        }
        SolveCore.solve(solvable, context, output)

        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertEquals(TerminationReason.Timeout, output.verdictContext?.terminationReason)
        assertEquals(0, points)
        assertTrue(output.incumbents.isEmpty())
    }
}
