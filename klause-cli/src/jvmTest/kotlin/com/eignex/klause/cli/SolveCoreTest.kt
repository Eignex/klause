package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.sourceSolvable
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.smtlib.smtRealValue
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.util.numbers.BigFraction
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.test.fail

class SolveCoreTest {
    @Test
    fun `source improvements should reach the output before terminal reporting without a duplicate final`() {
        val routes = listOf("quadratic-polynomial", "quadratic-integer", "mixed-product", "open-linear")
        for (route in routes) {
            val source = sourceFile(if (route == "mixed-product") ".fzn" else ".smt2", sourceText(route))
            val options = CliOptions(
                engine = if (route == "quadratic-integer") "ls" else "cp",
                parallel = 1,
                randomSeed = 17,
                exact = true,
                presolve = if (route == "open-linear") "off" else null,
                engineParams = if (route == "quadratic-integer") {
                    listOf("max-flips=100000", "nia-moves=2")
                } else {
                    emptyList()
                },
            )
            val context = RunContext(options)
            val session = if (route == "mixed-product") MiniZincMode.newSession() else SmtLibMode.newSession()
            val values = mutableListOf<BigFraction>()
            val output = object : RecordingOutput(session.output(context)) {
                override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                    assertNull(verdictContext, rendered)
                    values += when (objective) {
                        is SourceValue.Rational -> objective.value
                        else -> requireNotNull(assertIs<SourceValue.Algebraic>(objective).value.rational)
                    }
                    return true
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
            }

            SolveCore.solve(session.load(source.absolutePath, context), context, output)

            if (route == "quadratic-integer") {
                assertTrue(values.size >= 2, "expected multiple improvements: $values")
                assertTrue(values.last() <= BigFraction.ofLong(3), "expected <= 3, got ${values.last()}")
            } else {
                val expectedLast = when (route) {
                    "open-linear" -> 7L
                    "mixed-product" -> 0L
                    else -> 6L
                }
                assertEquals(BigFraction.ofLong(expectedLast), values.last())
            }
            assertTrue(values.zipWithNext().all { (previous, next) -> next < previous })
            assertNotNull(output.verdictContext)
            assertEquals(if (route == "quadratic-integer") Verdict.BEST_FOUND else Verdict.OPTIMAL, output.verdict)
        }
    }

    @Test
    fun `source publication cancellation should preserve its original exception without terminal claims`() {
        val model = oneThirdModel(numBoolVars = 2)
        val objective = LinearObjective(boolWeights = longArrayOf(-2, -1), constant = 7)
        val context = RunContext(CliOptions(engine = "cp", parallel = 1, randomSeed = 17, presolve = "off"))
        val solvable = sourceSolvable(model, objective, false, context, { "" }, { it.smtRealValue(0) })
        val expected = CancellationException("linear consumer cancelled")
        val values = mutableListOf<BigFraction>()
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                assertNull(verdictContext)
                assertTrue("(/ 1.0 3.0)" in rendered, rendered)
                values += assertIs<SourceValue.Rational>(objective).value
                if (values.size == 2) throw expected
                return true
            }
            override fun onComplete(verdict: Verdict) = error("cancelled publication cannot emit a terminal claim")
        }

        val thrown = assertFailsWith<CancellationException> { SolveCore.solve(solvable, context, output) }

        assertSame(expected, thrown)
        assertEquals(listOf(BigFraction.ofLong(7), BigFraction.ofLong(6)), values)
        assertNull(output.verdictContext)
    }

    @Test
    fun `open local search should publish its exact cost before incomplete terminal reporting`() {
        val model = oneThirdModel(numBoolVars = 0)
        val original = LinearObjective(realCoefficients = doubleArrayOf(1.0), constant = 7)
        for (maximize in listOf(false, true)) {
            val context = RunContext(CliOptions(engine = "ls", parallel = 1, engineParams = listOf("max-flips=12")))
            val solvable = sourceSolvable(
                model,
                if (maximize) original.negated() else original,
                maximize,
                context,
                { "" },
                { it.smtRealValue(0) },
            )
            val values = mutableListOf<BigFraction>()
            val output = object : RecordingOutput(SmtLibOutput()) {
                override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                    assertNull(verdictContext)
                    assertTrue("(/ 1.0 3.0)" in rendered, rendered)
                    values += assertIs<SourceValue.Rational>(objective).value
                    return true
                }
                override fun onVerdictContext(context: VerdictContext) {
                    assertEquals(false, context.completePool)
                    super.onVerdictContext(context)
                }
            }

            SolveCore.solve(solvable, context, output)

            assertEquals(listOf(BigFraction.ofLong(22) * BigFraction.ofLong(3).reciprocal()), values)
            assertNotNull(output.verdictContext)
            assertEquals(Verdict.BEST_FOUND, output.verdict)
        }
    }

    private fun sourceText(route: String): String = when (route) {
        "quadratic-polynomial" -> "(declare-const x Real) (assert (= x 1)) (minimize (- 7 (* x x))) (check-sat)"
        "open-linear" -> "(declare-const x Real) (assert (>= x 0)) (minimize (+ 7 x)) (check-sat)"
        "quadratic-integer" -> "(declare-const i Int) (assert (>= i 0)) (minimize (- 7 (* i i))) (check-sat)"
        else -> "var 0..1: i :: output_var; var float: r; var float: x :: output_var; var float: y :: output_var; " +
            "constraint int2float(i,r); constraint float_le(0.0,x); constraint float_le(x,1.0); " +
            "constraint float_times(r,x,y); solve minimize y;"
    }
}

// A model of `numBoolVars` free Booleans and one free real that its only row fixes at one third.
internal fun oneThirdModel(numBoolVars: Int): Problem = Problem.of(
    numBoolVars,
    0,
    emptyArray(),
    arrayOf(Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0)),
    numRealVars = 1,
    realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
    realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
)
