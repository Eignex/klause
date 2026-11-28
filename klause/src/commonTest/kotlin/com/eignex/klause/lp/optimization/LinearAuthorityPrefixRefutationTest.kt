package com.eignex.klause.lp.optimization

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class LinearAuthorityPrefixRefutationTest : RuntimeInitializedTest() {
    @Test
    fun `a checked cut should refute a shorter prefix after a base conflict`() {
        val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val z = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val y = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val half = BigFraction.ofLong(2).reciprocal()
        val two = BigFraction.ofLong(2)
        val source = SourceProofContext(SourceScope(SourceRevision("binary-prefix", "affine")), setOf(x, y, z), mapOf(
            "int/0/lower" to SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "int/0/upper" to SourcePremise(SourceInequality(mapOf(x to BigFraction.ONE), BigFraction.ONE)),
            "int/2/lower" to SourcePremise(SourceInequality(mapOf(y to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "int/2/upper" to SourcePremise(SourceInequality(mapOf(y to BigFraction.ONE), BigFraction.ONE)),
            "y fixed" to SourcePremise(SourceInequality(mapOf(y to BigFraction.ONE), BigFraction.ZERO)),
            "fractional upper" to SourcePremise(SourceInequality(mapOf(z to BigFraction.ONE), half)),
            "coupling" to SourcePremise(SourceInequality(mapOf(x to BigFraction.ONE, z to BigFraction.MINUS_ONE), half)),
        ))
        val xSide = SourceDerivation.IntegerRounding(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("coupling")),
            SourceDerivation.Combination.Term(BigFraction.ONE,
                SourceDerivation.IntegerRounding(SourceDerivation.Premise("fractional upper"))),
        )))
        val cut = LinearAuthorityCut(6, SourceInequality(mapOf(x to two, y to BigFraction.ONE), BigFraction.ZERO),
            SourceDerivation.Combination(listOf(
                SourceDerivation.Combination.Term(two, xSide),
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("y fixed")),
            )))
        val funding = SourceLpFunding(2_000_000L, 8L * 1024L * 1024L).apply { grant(2_000_000L) }
        val query = assertNotNull(LinearAuthorityQuery.prepare(source, null, ExecutionControl.Never))

        val evidence = LinearAuthorityPrefixRefutation(query, SourceLpBudget(funding = funding), ExecutionControl.Never,
            { _, _ -> }).find(sequenceOf(cut))

        val refutation = assertNotNull(evidence)
        assertEquals(SourceClaim.Refutation, refutation.claim)
        assertEquals(SourceCondition(lower = mapOf(x to BigFraction.ONE)), refutation.scope.condition)
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source.atScope(refutation.scope))
            .verify(refutation))
    }
}
