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
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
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
