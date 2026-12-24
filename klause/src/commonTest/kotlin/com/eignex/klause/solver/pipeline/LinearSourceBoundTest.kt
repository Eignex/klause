package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.portfolio.finiteObjectiveBound
import com.eignex.klause.presolve.ObjectiveAdjustment
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class LinearSourceBoundTest {
    @Test
    fun `finite source bounds should preserve original units and objective direction`() {
        for (sense in ObjectiveSense.entries) {
            val third = SemanticRational.of(BIG_ONE, bigIntOf(3))
            val source = LinearSourceProblem(
                listOf(sourceVariable("x", true, 0L, 1L),
                    sourceVariable("r", false, 0L, 1L)),
                listOf(LinearSourceRow(sourceTerms(0 to 1L, 1 to 1L),
                    lower = SemanticRational.of(BIG_ONE, bigIntOf(2)))),
                LinearSourceObjective(listOf(LinearSourceTerm(0, third), LinearSourceTerm(1, third)),
                    SemanticRational.of(BIG_ONE, bigIntOf(10)), sense),
            )
            val invocation = prepareSource(
                source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, maximize = sense == ObjectiveSense.MAXIMIZE,
            )

            val result = assertIs<SourceExecutionResult.Finite>(SourceSetup.execute(SourceExecutionRequest(
                invocation, ExecutionOptions(), presolveConfig = PresolveConfig.NONE)))

            val bound = assertNotNull(result.linearSource?.nativeObjectiveBound)
            val expected = if (sense == ObjectiveSense.MINIMIZE) BigFraction.of(bigIntOf(4), bigIntOf(15))
            else BigFraction.of(bigIntOf(23), bigIntOf(30))
            assertEquals(expected, bound.value)
            assertEquals(sense, bound.sense)
            assertFalse(bound.strict)
        }
    }

    @Test
    fun `finite bound translation should retain strictness through objective adjustment`() {
        val model = Problem(0, 0, emptyArray(), emptyArray())
        val scope = SourceScope(SourceRevision("working", "exact"),
            objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))
        val evidence = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ofLong(2), strict = true),
            SourceDerivation.Unavailable("native claim"))
        val mapping = SourceMapping(model, model, TransformationGuarantees.IDENTITY,
            objectiveAdjustment = ObjectiveAdjustment(BigFraction.ofLong(3), BigFraction.ofLong(5)))

        val bound = assertNotNull(finiteObjectiveBound(evidence, mapping))

        assertEquals(BigFraction.ofLong(11), bound.value)
        assertSame(evidence, bound.evidence)
        assertEquals(true, assertIs<SourceClaim.Bound>(bound.evidence.claim).strict)
    }

    @Test
    fun `a mapping without objective preservation should withhold its bound`() {
        val model = Problem(0, 0, emptyArray(), emptyArray())
        val scope = SourceScope(SourceRevision("working", "exact"),
            objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))
        val evidence = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE),
            SourceDerivation.Unavailable("native claim"))
        val mapping = SourceMapping(model, model, TransformationGuarantees.IDENTITY.copy(objective = false))

        val bound = finiteObjectiveBound(evidence, mapping)

        assertNull(bound)
    }

    @Test
    fun `restricted source claims should withhold a nominal global bound`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("r", false, 0L, 1L)), emptyList(), LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
        val prepared = assertNotNull(invocation.linearSource)
        val scope = SourceScope(SourceRevision("working", "exact"),
            objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))
        val evidence = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE),
            SourceDerivation.Unavailable("native claim"))
        val conditioned = SourceEvidence(scope.copy(condition = SourceCondition(lower = mapOf(
            SourceCoordinate(SourceCoordinate.Kind.Real, 0) to BigFraction.ONE))), evidence.claim,
            evidence.derivation)

        assertNull(prepared.qualifyBound(evidence, unrestricted = false))
        assertNull(prepared.qualifyBound(conditioned, unrestricted = true))
    }
}
