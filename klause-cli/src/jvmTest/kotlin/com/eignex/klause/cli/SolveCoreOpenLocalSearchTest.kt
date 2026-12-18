package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.sourceSolvable
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.mode.renderOpenTheoryModel
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class SolveCoreOpenLocalSearchTest(private val maximize: Boolean) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "maximize={0}")
        fun variants(): List<Array<Boolean>> = listOf(arrayOf(false), arrayOf(true))
    }

    @Test
    fun `open local search should publish its exact cost before incomplete terminal reporting`() {
        val model = Problem.of(
            0,
            0,
            emptyArray(),
            arrayOf(
                Linear(
                    intArrayOf(),
                    doubleArrayOf(),
                    intArrayOf(0),
                    doubleArrayOf(3.0),
                    LinearOp.EQ,
                    1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val original = LinearObjective(realCoefficients = doubleArrayOf(1.0), constant = 7)
        val context = RunContext(
            CliOptions(
                engine = "ls",
                parallel = 1,
                engineParams = listOf("max-flips=12"),
            ),
        )
        val solvable = sourceSolvable(model, if (maximize) original.negated() else original, maximize, context,
            { "" }, { renderOpenTheoryModel(emptyMap(), emptyMap(), mapOf("x" to 0), it) })
        val values = mutableListOf<BigFraction>()
        var terminal = false
        var completed: Verdict? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                assertFalse(terminal)
                assertTrue("(/ 1.0 3.0)" in rendered, rendered)
                values += assertIs<SourceValue.Rational>(objective).value
                return true
            }
            override fun onVerdictContext(context: VerdictContext) {
                assertEquals(false, context.completePool)
                terminal = true
            }
            override fun onComplete(verdict: Verdict) {
                completed = verdict
            }
        }

        SolveCore.solve(solvable, context, output)

        assertEquals(listOf(BigFraction.ofLong(22) * BigFraction.ofLong(3).reciprocal()), values)
        assertTrue(terminal)
        assertEquals(Verdict.BEST_FOUND, completed)
    }
}
