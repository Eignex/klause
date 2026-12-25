package com.eignex.klause.evidence

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SourceResultEvidenceTest {
    private val scope = SourceScope(SourceRevision("original-source", "exact-affine-v1"))
    private val context = SourceProofContext(scope, emptySet(), mapOf("conflict" to premise(-1L)))

    @Test
    fun `mismatched captured invocation scopes should reject the result package`() {
        val other = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val result = SourceResultEvidence(
            scope,
            listOf(
                SourceEvidence(
                    other,
                    SourceClaim.Refutation,
                    SourceDerivation.Premise("conflict"),
                ),
            ),
        )

        assertIs<SourceEvidenceCheck.Rejected>(result.verify(SourceClaim.Refutation, context))
    }

    @Test
    fun `publication should capture a producer owned derivation list`() {
        val derivations = mutableListOf(
            SourceEvidence(
                scope,
                SourceClaim.Refutation,
                SourceDerivation.Premise("conflict"),
            ),
        )
        val result = SourceResultEvidence(scope, derivations)
        derivations.clear()

        assertIs<SourceEvidenceCheck.Checked>(result.verify(SourceClaim.Refutation, context))
    }

    @Test
    fun `unavailable local capture should not mask a supported worker import`() {
        val missing = SourceEvidence(
            scope,
            SourceClaim.Refutation,
            SourceDerivation.Unavailable("local traversal not captured"),
        )
        val imported = SourceEvidence(
            scope,
            SourceClaim.Refutation,
            SourceDerivation.Import(
                SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict")),
            ),
        )

        for (derivations in listOf(listOf(missing, imported), listOf(imported, missing))) {
            val result = SourceResultEvidence(scope, derivations)

            assertIs<SourceEvidenceCheck.Checked>(result.verify(SourceClaim.Refutation, context))
        }
    }

    @Test
    fun `invalid proof proposals should not fall back to a supported alternative`() {
        val invalid = SourceEvidence(
            scope,
            SourceClaim.Refutation,
            SourceDerivation.Combination(
                listOf(
                    SourceDerivation.Combination.Term(BigFraction.MINUS_ONE, SourceDerivation.Premise("conflict")),
                ),
            ),
        )
        val supported = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val result = SourceResultEvidence(scope, listOf(invalid, supported))

        assertIs<SourceEvidenceCheck.Rejected>(result.verify(SourceClaim.Refutation, context))
    }

    @Test
    fun `unavailable capture should not authorize an import with stronger conditions`() {
        val condition = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val imported = SourceEvidence(
            scope,
            SourceClaim.Refutation,
            SourceDerivation.Import(
                SourceEvidence(condition, SourceClaim.Refutation, SourceDerivation.Premise("conflict")),
            ),
        )
        val missing = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Unavailable("missing traversal"))
        val result = SourceResultEvidence(scope, listOf(missing, imported))

        assertIs<SourceEvidenceCheck.Rejected>(result.verify(SourceClaim.Refutation, context))
    }

    private fun workBudget(limit: Long): ExecutionControl {
        var used = 0L
        return ExecutionControl(Cancellation { used >= limit }, WorkMeter { units -> used += units })
    }

    @Test
    fun `alternative captures should not renew the containing caller work budget`() {
        val missing = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Unavailable("missing traversal"))
        val supported = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val result = SourceResultEvidence(scope, List(20) { missing } + supported)

        val checked = result.verify(SourceClaim.Refutation, context, workBudget(8L))

        assertIs<SourceEvidenceCheck.Unavailable>(checked)
    }

    @Test
    fun `deep result evidence exceeding former depth cap should verify under caller work budget`() {
        var deep: SourceDerivation = SourceDerivation.Premise("conflict")
        repeat(500) { deep = SourceDerivation.IntegerRounding(deep) }
        val result = SourceResultEvidence(scope, listOf(SourceEvidence(scope, SourceClaim.Refutation, deep)))

        assertEquals(SourceEvidenceCheck.Checked, result.verify(SourceClaim.Refutation, context, workBudget(100_000L)))
        assertIs<SourceEvidenceCheck.Unavailable>(result.verify(SourceClaim.Refutation, context, workBudget(50L)))
    }
}
