package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MODES
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.result.TerminationReason
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

// One small satisfiable source of each input format, by file extension.
internal val formatSources: Map<String, String> = mapOf(
    "cnf" to "p cnf 1 1\n1 0\n",
    "opb" to "+1 x1 +1 x2 >= 1 ;\n",
    "wcnf" to "h 1 2 0\n3 -1 0\n",
    "fzn" to "var 1..3: x :: output_var; constraint int_le(2, x); solve minimize x;",
    "xml" to """<instance type="CSP"><variables><var id="a"> 1..3 </var><var id="b"> 1..3 </var></variables>
        <constraints><allDifferent> a b </allDifferent></constraints></instance>""",
    "smt2" to "(declare-const x Int) (assert (<= 2 x 5)) (check-sat)",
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
    "nl" to """
        g3 1 1 0
         1 1 0 0 0
         0 0
         0 0
         0 0 0
         0 0 0 1
         0 0 0 0 0
         1 0
         0 0
         0 0 0 0 0
        C0
        n0
        r
        1 4
        b
        0 0 10
        k0
        J0 1
        0 1
    """.trimIndent() + "\n",
)

@RunWith(Parameterized::class)
class RunTimeLimitTest(private val extension: String) {
    companion object {
        // An SMT-LIB script runs its commands in a session, which SmtLibSessionCliTest covers.
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun extensions(): List<String> = (formatSources.keys - "smt2").toList()
    }

    @Test
    fun `a time limit that ran out before the source was read should end the run as unknown by timeout`() {
        // The clock of the process starts at zero, so this run began before it and its limit has passed.
        val context = RunContext(
            CliOptions(engine = "cp", parallel = 1, timeLimitMs = 10L), clock = RunClock { -1_000L },
        )
        var points = 0
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
                points++
            }
        }
        val source = sourceFile(".$extension", formatSources.getValue(extension))

        val solvable = MODES.first { extension in it.extensions }.newSession().load(source.absolutePath, context)
        SolveCore.solve(solvable, context, output)

        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertEquals(TerminationReason.Timeout, output.verdictContext?.terminationReason)
        assertEquals(0, points)
        assertTrue(output.incumbents.isEmpty())
    }
}
