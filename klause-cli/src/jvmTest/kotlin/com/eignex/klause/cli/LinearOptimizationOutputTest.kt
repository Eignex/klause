package com.eignex.klause.cli
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.reportLinearOptimization
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceInequality
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourcePremise
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.optimizeLinear
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame

@RunWith(Parameterized::class)
class LinearOptimizationOutputTest(
    private val result: LinearOptimizationResult,
    private val expected: String,
    private val exhausted: Boolean,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{1} budgetExhausted={2}")
        fun terminals(): List<Array<Any>> {
            val x = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
            val scope = SourceScope(SourceRevision("terminal-output", "exact-affine"),
                objective = SourceObjective("x", ObjectiveSense.MINIMIZE))
            return listOf(Verdict.OPTIMAL, Verdict.UNSATISFIABLE, Verdict.UNBOUNDED).flatMap { verdict ->
                val premises = buildMap {
                    if (verdict != Verdict.UNBOUNDED) {
                        put("lower", SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE),
                            BigFraction.ZERO)))
                    }
                    if (verdict == Verdict.UNSATISFIABLE) {
                        put("upper", SourcePremise(SourceInequality(mapOf(x to BigFraction.ONE),
                            BigFraction.MINUS_ONE)))
                    }
                }
                val context = SourceProofContext(scope, setOf(x), premises, mapOf(x to BigFraction.ONE))
                val result = OpenTheoryPipeline.optimizeLinear(context)
                listOf(false, true).map { exhausted -> arrayOf(result, verdict.name, exhausted) }
            }
        }
    }

    @Test
    fun `a late exhausted budget should preserve a completed linear verdict`() {
        var retained: LinearOptimizationResult? = null
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onLinearResult(result: LinearOptimizationResult) {
                retained = result
            }
        }

        reportLinearOptimization(result, { "point" }, output, ArithmeticPublication(output), false, 0L, true,
            budgetExhausted = { exhausted })

        assertEquals(expected, output.verdict?.name)
        assertSame(result, retained)
        assertEquals(exhausted, assertNotNull(output.verdictContext).budgetExhausted)
        assertEquals(result.reason, assertNotNull(output.verdictContext).terminationReason)
    }
}
