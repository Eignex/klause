package com.eignex.klause.lowering

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class QuadraticSourceBuilderTest {

    @Test
    fun `binary square collapses to original column without allocating a product definition`() {
        val vars = listOf(
            LinearSourceVariable("b", integer = true, lower = SemanticRational.ZERO, upper = SemanticRational.ONE),
            LinearSourceVariable("x", false, lower = SemanticRational.ZERO, upper = SemanticRational.ofLong(10L)),
            LinearSourceVariable("g", true, lower = SemanticRational.ZERO, upper = SemanticRational.ofLong(3L)),
        )
        val source = LinearSourceProblem(
            variables = vars,
            rows = emptyList(),
            objective = LinearSourceObjective(emptyList(), SemanticRational.ZERO, ObjectiveSense.MINIMIZE),
            semantics = EffectiveSourceSemantics(SourceSemantics(SourceFormat.LP), SourceSemantics(SourceFormat.LP)),
            binaryColumns = setOf(0),
        )
        val builder = QuadraticSourceBuilder(source)

        val bSq = builder.product(0, 0)
        val xSq = builder.product(1, 1)
        val gSq = builder.product(2, 2)
        val problem = builder.finish(emptyList(), source.objective)

        assertEquals(0, bSq)
        assertNotEquals(1, xSq)
        assertNotEquals(2, gSq)
        assertEquals(2, problem.definitions.size)
    }

    @Test
    fun `zero one bounded integer square collapses under small tolerance but not under unit tolerance`() {
        val vars = listOf(
            LinearSourceVariable("z", integer = true, lower = SemanticRational.ZERO, upper = SemanticRational.ONE),
        )
        val tight = SourceSemantics(
            format = SourceFormat.LP,
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(1_000_000L)),
            ),
        )
        val wide = SourceSemantics(
            format = SourceFormat.LP,
            feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ONE),
        )
        val tightSource = LinearSourceProblem(
            vars, emptyList(), null, EffectiveSourceSemantics(tight, tight), emptySet(),
        )
        val wideSource = LinearSourceProblem(vars, emptyList(), null, EffectiveSourceSemantics(wide, wide), emptySet())

        val tightBuilder = QuadraticSourceBuilder(tightSource)
        val wideBuilder = QuadraticSourceBuilder(wideSource)

        assertEquals(0, tightBuilder.product(0, 0))
        assertTrue(tightBuilder.finish(emptyList(), null).hasAffineForm)
        assertNotEquals(0, wideBuilder.product(0, 0))
        assertEquals(1, wideBuilder.finish(emptyList(), null).definitions.size)
    }

    @Test
    fun `diagonal binary quadratic LP collapses to affine form and solves to exact optimum`() {
        val lpText = """
            Minimize
              obj: -2 x1 + x2 + [ 6 x1 ^ 2 - 8 x2 ^ 2 ] / 2
            Subject To
              c1: x1 + x2 >= 1
            Binaries
              x1 x2
            End
        """.trimIndent()
        val parsed = Lp.parse(lpText)
        val ready = assertIs<DeferredSourceOutcome.Ready>(parsed.prepare(ProblemSettings()))
        val quad = assertIs<QuadraticSourceProblem>(ready.attachment.originalSource)
        assertTrue(quad.hasAffineForm)

        val inv = prepareSource(
            SourceAttachment(parsed, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val result = SourceSetup.execute(
            SourceExecutionRequest(
                inv,
                finiteRequest = { shape ->
                    finiteRequest(
                        shape,
                        presolveConfig = PresolveConfig.parse("off"),
                        explicitPresolveConfig = true,
                        presolveBudget = PresolveBudget(8_000_000L),
                        randomSeed = 1L,
                        nodeBudget = NodeBudget(1_000L),
                    )
                },
                polynomial = PolynomialTheoryParams(
                    strategy = PolynomialStrategyParams(
                        backtrack = BacktrackParams(randomSeed = 0L, nodeBudget = NodeBudget(1_000L)),
                    ),
                ),
            ),
            SourceExecutionCallbacks(),
        )

        val opt = assertIs<SourceAnswer.Optimal>(result.answer)
        val value = assertIs<SourceValue.Rational>(opt.value).value.toDouble()
        assertEquals(-3.0, value, 1e-6)
    }
}
