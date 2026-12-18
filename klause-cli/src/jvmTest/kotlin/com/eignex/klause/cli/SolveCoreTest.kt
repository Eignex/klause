package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.test.fail

@RunWith(Parameterized::class)
class SolveCoreTest(private val route: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun routes(): List<String> = listOf("quadratic-polynomial", "quadratic-integer", "mixed-product", "open-linear")
    }

    @Test
    fun `source improvements should reach the output before terminal reporting without a duplicate final`() {
        val source = File.createTempFile("solve-core-stream", if (route == "mixed-product") ".fzn" else ".smt2")
        source.writeText(sourceText())
        val options = CliOptions(
            engine = if (route == "quadratic-integer") "ls" else "cp",
            parallel = 1,
            randomSeed = 17,
            exact = true,
            presolve = if (route == "open-linear") "off" else null,
            engineParams = if (route == "quadratic-integer") listOf("max-flips=100000", "nia-moves=2") else emptyList(),
        )
        val context = RunContext(options)
        val session = if (route == "mixed-product") MiniZincMode.newSession() else SmtLibMode.newSession()
        val values = mutableListOf<BigFraction>()
        var terminal = false
        var completed: Verdict? = null
        val output = object : ForwardingOutput(session.output(context)) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                assertFalse(terminal, rendered)
                values += when (objective) {
                    is SourceValue.Rational -> objective.value
                    else -> requireNotNull(assertIs<SourceValue.Algebraic>(objective).value.rational)
                }
                return true
            }
            override fun onVerdictContext(context: VerdictContext) {
                terminal = true
            }
            override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
                assertEquals(null, rendered)
            }
            override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
                fail("accepted arithmetic publication must not render another solution: $rendered")
            }
            override fun onExactSolution(rendered: String, objective: BigFraction) {
                fail("accepted arithmetic publication must not render another solution: $rendered")
            }
            override fun onComplete(verdict: Verdict) {
                completed = verdict
            }
        }

        try {
            SolveCore.solve(session.load(source.absolutePath, context), context, output)
        } finally {
            source.delete()
        }

        val expectedLast = when (route) {
            "quadratic-integer" -> 3L
            "open-linear" -> 7L
            "mixed-product" -> 0L
            else -> 6L
        }
        assertEquals(BigFraction.ofLong(expectedLast), values.last())
        assertTrue(values.zipWithNext().all { (previous, next) -> next < previous })
        assertTrue(terminal)
        assertEquals(if (route == "quadratic-integer") Verdict.BEST_FOUND else Verdict.OPTIMAL, completed)
    }

    private fun sourceText(): String = when (route) {
        "quadratic-polynomial" -> """
            (declare-const x Real)
            (assert (= x 1)) (minimize (- 7 (* x x))) (check-sat)
        """.trimIndent()

        "open-linear" -> """
            (declare-const x Real)
            (assert (>= x 0))
            (minimize (+ 7 x)) (check-sat)
        """.trimIndent()

        "quadratic-integer" -> """
            (declare-const i Int) (assert (>= i 0))
            (minimize (- 7 (* i i))) (check-sat)
        """.trimIndent()

        else -> """
            var 0..1: i :: output_var;
            var float: r;
            var float: x :: output_var;
            var float: y :: output_var;
            constraint int2float(i,r);
            constraint float_le(0.0,x);
            constraint float_le(x,1.0);
            constraint float_times(r,x,y);
            solve minimize y;
        """.trimIndent()
    }
}
