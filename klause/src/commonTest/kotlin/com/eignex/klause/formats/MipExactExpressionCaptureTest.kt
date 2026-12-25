package com.eignex.klause.formats

import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class MipExactExpressionCaptureTest {
    private val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

    private fun solveExactLp(text: String): SourceAnswer {
        val model = Lp.parse(text, exact)
        val invocation = prepareSource(SourceAttachment(model, ProblemSettings()), engine = FiniteEngine.FIXED)
        return SourceSetup.execute(SourceExecutionRequest(invocation)).answer
    }

    @Test
    fun `exact logarithm capture admits positive arguments below the numerical domain margin`() {
        val feasible = solveExactLp(
            """
            Subject To
              fix: x = 1e-12
            Bounds
              x free
            Nonlinear Constraints
              r: (LOG, -1, -1) (VARIABLE, x, 0) <= 0
            End
            """.trimIndent(),
        )
        assertIs<SourceAnswer.Satisfied>(feasible)

        val atZero = solveExactLp(
            """
            Subject To
              fix: x = 0
            Bounds
              x free
            Nonlinear Constraints
              r: (LOG, -1, -1) (VARIABLE, x, 0) <= 0
            End
            """.trimIndent(),
        )
        assertIs<SourceAnswer.Infeasible>(atZero)

        val x = functionVariable(0)
        for (opcode in listOf(MipExpressionOpcode.LOG, MipExpressionOpcode.LOG2, MipExpressionOpcode.LOG10)) {
            val tree = MipExpressionTree.Capture().apply {
                add(opcode, MipExpressionData.None, -1) { error(it) }
                add(MipExpressionOpcode.VARIABLE, MipExpressionData.Variable("x"), 0) { error(it) }
            }.finish { error(it) }
            val capture = MipExactExpressionCapture(1, { x }, { null }, ExecutionControl.Never)
            capture.capture(tree)
            assertEquals(
                TranscendentalFormula.Atom(x, PolynomialRelation.GT, functionConstant(BigFraction.ZERO)),
                capture.domains.first(),
                opcode.name,
            )
        }
    }

    @Test
    fun `exact division capture admits nonzero divisors inside the numerical domain margin`() {
        for ((divisor, quotient) in listOf("1e-12" to "1000000000000", "-1e-12" to "-1000000000000")) {
            val feasible = solveExactLp(
                """
                Subject To
                  fix: x = $divisor
                Bounds
                  x free
                Nonlinear Constraints
                  r: (DIVIDE, -1, -1) (CONSTANT, 1, 0) (VARIABLE, x, 0) = $quotient
                End
                """.trimIndent(),
            )
            assertIs<SourceAnswer.Satisfied>(feasible, divisor)
        }

        val atZero = solveExactLp(
            """
            Subject To
              fix: x = 0
            Bounds
              x free
            Nonlinear Constraints
              r: (DIVIDE, -1, -1) (CONSTANT, 1, 0) (VARIABLE, x, 0) = 0
            End
            """.trimIndent(),
        )
        assertIs<SourceAnswer.Infeasible>(atZero)
    }

    @Test
    fun `exact negative power capture admits bases below the numerical domain margin`() {
        val cases = listOf(
            Triple("1e-12", "-1", "1000000000000"),
            Triple("-1e-12", "-1", "-1000000000000"),
            Triple("1e-12", "-0.5", "1000000"),
        )
        for ((base, exponent, expected) in cases) {
            val feasible = solveExactLp(
                """
                Subject To
                  fix: x = $base
                Bounds
                  x free
                Nonlinear Constraints
                  r: (POW, -1, -1) (VARIABLE, x, 0) (CONSTANT, $exponent, 0) = $expected
                End
                """.trimIndent(),
            )
            assertIs<SourceAnswer.Satisfied>(feasible, "$base^$exponent")
        }

        for (exponent in listOf("-1", "-0.5")) {
            val atZero = solveExactLp(
                """
                Subject To
                  fix: x = 0
                Bounds
                  x free
                Nonlinear Constraints
                  r: (POW, -1, -1) (VARIABLE, x, 0) (CONSTANT, $exponent, 0) = 0
                End
                """.trimIndent(),
            )
            assertIs<SourceAnswer.Infeasible>(atZero, "0^$exponent")
        }
    }
}
