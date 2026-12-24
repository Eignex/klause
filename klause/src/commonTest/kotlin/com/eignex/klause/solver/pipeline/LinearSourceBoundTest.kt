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
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.portfolio.finiteObjectiveBound
import com.eignex.klause.presolve.ObjectiveAdjustment
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.prepareSource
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
    private val scope = SourceScope(SourceRevision("working", "exact"),
        objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))

    private fun nativeClaim(bound: SourceClaim.Bound) =
        SourceEvidence(scope, bound, SourceDerivation.Unavailable("native claim"))

    @Test
    fun `finite source bounds should preserve original units and objective direction`() {
        for (sense in ObjectiveSense.entries) {
            val third = oneOver(3)
            val source = halfCover(LinearSourceObjective(
                listOf(LinearSourceTerm(0, third), LinearSourceTerm(1, third)), oneOver(10), sense,
            ))
            val invocation = prepareSource(
                source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, maximize = sense == ObjectiveSense.MAXIMIZE,
            )

            val result = assertIs<SourceExecutionResult.Finite>(invocation.solveUnpresolved())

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
        val evidence = nativeClaim(SourceClaim.Bound(BigFraction.ofLong(2), strict = true))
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
        val evidence = nativeClaim(SourceClaim.Bound(BigFraction.ONE))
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
        val evidence = nativeClaim(SourceClaim.Bound(BigFraction.ONE))
        val conditioned = SourceEvidence(scope.copy(condition = SourceCondition(lower = mapOf(
            SourceCoordinate(SourceCoordinate.Kind.Real, 0) to BigFraction.ONE))), evidence.claim,
            evidence.derivation)

        assertNull(prepared.qualifyBound(evidence, unrestricted = false))
        assertNull(prepared.qualifyBound(conditioned, unrestricted = true))
    }
}
