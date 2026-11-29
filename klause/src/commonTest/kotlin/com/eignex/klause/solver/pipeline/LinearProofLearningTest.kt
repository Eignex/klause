package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.LinearPinnedObjective
import com.eignex.klause.lp.optimization.LinearPinnedRefutation
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LinearProofLearningTest {
    private val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
    private val y = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
    private val guard = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
    private val scope = SourceScope(SourceRevision("learning-source", "exact-affine"),
        objective = SourceObjective("x", ObjectiveSense.MINIMIZE))
    private val zero = BigFraction.ZERO
    private val one = BigFraction.ONE

    @Test
    fun `a checked refutation should exclude the unit side after an unrelated decision retracts`() {
        val opening = scope.condition.bound(y, zero, upper = false)
        val local = SourceProofContext(scope.copy(condition = opening), setOf(x, y, guard), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE), mapOf(0 to true)),
        ))
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = true)),
        )))
        val policy = learning(local)
        val condition = opening.pin(0, true).bound(x, zero, upper = true).bound(y, one, upper = false)
        policy.retain(SourceEvidence(local.scope.copy(condition = condition), SourceClaim.Refutation, proof))

        val match = assertNotNull(policy.find(opening.pin(0, true)) { null })

        assertEquals(x, match.missing?.coordinate)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(local.withLinearAuthority().atScope(match.evidence.scope)).verify(match.evidence))
        assertNull(policy.find(opening.pin(0, false)) { null })
        assertNull(policy.find(SourceCondition().pin(0, true)) { null })
    }

    @Test
    fun `an objective bound should be used only under a compatible incumbent cutoff`() {
        val local = SourceProofContext(scope, setOf(x, y), emptyMap(), mapOf(x to one))
        val policy = learning(local)
        val condition = scope.condition.bound(x, one, upper = false).bound(y, zero, upper = true)
        val claim = SourceClaim.Bound(SourceValue.Rational(one))
        val derivation = LinearPinnedObjective(SourceDerivation.Assumption(x, upper = false))
        policy.retain(SourceEvidence(scope.copy(condition = condition), claim, derivation))

        val accepted = assertNotNull(policy.find(scope.condition) { one })

        assertEquals(claim, accepted.evidence.claim)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(local.withLinearAuthority().atScope(accepted.evidence.scope)).verify(accepted.evidence))
        assertNull(policy.find(scope.condition) { BigFraction.ofLong(2) })
        assertNull(policy.find(scope.condition) { null })
    }

    @Test
    fun `a cancelled lookup should leave the checked proof available on resume`() {
        val local = SourceProofContext(scope, setOf(x, y), emptyMap(), mapOf(x to one))
        var cancelled = false
        val policy = learning(local, ExecutionControl { cancelled })
        val condition = scope.condition.bound(x, one, upper = false).bound(y, zero, upper = true)
        policy.retain(SourceEvidence(scope.copy(condition = condition), SourceClaim.Bound(SourceValue.Rational(one)),
            LinearPinnedObjective(SourceDerivation.Assumption(x, upper = false))))

        cancelled = true
        assertNull(policy.find(scope.condition) { one })
        cancelled = false

        assertNotNull(policy.find(scope.condition) { one })
    }

    @Test
    fun `a learned cutoff proof should establish a weaker final objective bound`() {
        val local = SourceProofContext(scope, setOf(x, y), emptyMap(), mapOf(x to one))
        val policy = learning(local)
        val condition = scope.condition.bound(x, one, upper = false).bound(y, zero, upper = true)
        policy.retain(SourceEvidence(scope.copy(condition = condition), SourceClaim.Bound(SourceValue.Rational(one)),
            LinearPinnedObjective(SourceDerivation.Assumption(x, upper = false))))
        val match = assertNotNull(policy.find(scope.condition) { zero })
        val weaker = match.evidence.copy(claim = SourceClaim.Bound(SourceValue.Rational(zero), strict = true))

        val checked = SourceEvidenceVerifier(local.withLinearAuthority().atScope(weaker.scope)).verify(weaker)

        assertEquals(SourceEvidenceCheck.Checked, checked)
    }

    @Test
    fun `a compact proof should preserve an implicitly established integer guard`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val local = SourceProofContext(scope, setOf(x, y, other), mapOf(
            "x-low" to SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE), zero)),
            "x-high" to SourcePremise(SourceInequality(mapOf(x to one), zero)),
            "guarded" to SourcePremise(SourceInequality(mapOf(y to BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE), emptyMap(), mapOf(x to zero)),
        ))
        val policy = learning(local)
        val condition = scope.condition.bound(y, zero, upper = true).bound(other, one, upper = false)
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("guarded")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(y, upper = true)),
        )))
        policy.retain(SourceEvidence(scope.copy(condition = condition), SourceClaim.Refutation, proof))

        val match = assertNotNull(policy.find(scope.condition) { null })

        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(local.withLinearAuthority().atScope(match.evidence.scope)).verify(match.evidence))
    }

    private fun learning(local: SourceProofContext, stop: ExecutionControl = ExecutionControl.Never): LinearProofLearning {
        val funding = SourceLpFunding(1_000_000L, 1_000_000L).also { it.grant(1_000_000L) }
        return LinearProofLearning(local, SourceLpBudget(funding = funding), funding, stop) {}
    }
}
