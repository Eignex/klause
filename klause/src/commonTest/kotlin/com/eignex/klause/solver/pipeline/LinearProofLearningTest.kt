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
import kotlin.test.assertIs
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
    fun `a checked refutation should close a stronger region after an unrelated decision retracts`() {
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

        val sibling = opening.bound(x, BigFraction.MINUS_ONE, upper = true)
        val match = assertNotNull(policy.find(sibling.pin(0, true)) { null })

        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(local.withLinearAuthority().atScope(match.evidence.scope)).verify(match.evidence))
        assertNull(policy.find(sibling.pin(0, false)) { null })
        assertNull(policy.find(SourceCondition().bound(x, zero, upper = true).pin(0, true)) { null })
        assertNull(policy.find(opening.pin(0, true).bound(x, one, upper = false)) { null })
    }

    @Test
    fun `checking a reduced refutation should not fund unrelated source coordinates`() {
        val premise = SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE))
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = true)),
        )))
        val condition = scope.condition.bound(x, zero, upper = true)
        val original = condition.bound(y, one, upper = false)
        val work = listOf(0, 40).map { extra ->
            val coordinates = (2 until 2 + extra).mapTo(linkedSetOf(x, y)) {
                SourceCoordinate(SourceCoordinate.Kind.Integer, it)
            }
            val policy = learning(SourceProofContext(scope, coordinates, mapOf("lower" to premise)))
            policy.retain(SourceEvidence(scope.copy(condition = original), SourceClaim.Refutation, proof))
            assertNotNull(policy.find(condition) { null })
            policy.observations().getValue("numericalProofLearningInfeasibilityScopeWork")
        }

        assertEquals(work[0], work[1])
    }

    @Test
    fun `a two sided proof should yield a checked unit under either known side`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val local = SourceProofContext(scope, setOf(x, y, other), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE, y to BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE)),
        ))
        val original = scope.condition.bound(x, zero, upper = true).bound(y, zero, upper = true)
            .bound(other, one, upper = false)
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("sum")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = true)),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(y, upper = true)),
        )))
        for ((known, missing) in listOf(x to y, y to x)) {
            val policy = learning(local)
            policy.retain(SourceEvidence(scope.copy(condition = original), SourceClaim.Refutation, proof))
            assertNull(policy.observations()["learningSourceRefutationAdmitted"])
            val region = scope.condition.bound(missing, one, upper = true).bound(known, zero, upper = true)
            val match = assertNotNull(policy.find(region) { null })

            assertEquals(missing, match.missing?.coordinate)
            assertEquals(
                SourceEvidenceCheck.Checked,
                SourceEvidenceVerifier(local.withLinearAuthority().atScope(match.evidence.scope))
                    .verify(match.evidence),
            )
            assertNull(policy.find(region, allowUnit = false) { null })
            assertNull(policy.find(scope.condition) { null })
            assertEquals(1L, policy.observations()["learningSourceRefutationAdmitted"])
        }
    }

    @Test
    fun `a refutation should offer one unit while preserving whole region reuse`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val local = SourceProofContext(scope, setOf(x, y, other), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(x to one, y to one), zero)),
        ))
        val policy = learning(local)
        val region = scope.condition.bound(x, one, upper = false)
        val whole = region.bound(y, zero, upper = false)
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("sum")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = false)),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(y, upper = false)),
        )))
        val original = whole.bound(other, one, upper = false)
        policy.retain(SourceEvidence(scope.copy(condition = original), SourceClaim.Refutation, proof))
        assertNull(assertNotNull(policy.find(whole) { null }).missing)

        assertNotNull(policy.find(region) { null }?.missing)

        assertNull(policy.find(region) { null })
        assertNull(assertNotNull(policy.find(whole) { null }).missing)
    }

    @Test
    fun `whole region learning requires the anchored restrictions before closing`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val local = SourceProofContext(scope, setOf(x, y, other), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(x to one, y to one), zero)),
        ))
        val policy = learning(local, wholeRegionsOnly = true)
        val partial = scope.condition.bound(x, one, upper = false)
        val whole = partial.bound(y, zero, upper = false)
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("sum")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = false)),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(y, upper = false)),
        )))
        val original = whole.bound(other, one, upper = false)
        policy.retain(SourceEvidence(scope.copy(condition = original), SourceClaim.Refutation, proof))

        assertNull(policy.find(partial) { null })
        val match = assertNotNull(policy.find(whole) { null })
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(local.withLinearAuthority().atScope(match.evidence.scope)).verify(match.evidence))
    }

    @Test
    fun `a refutation waits for both bounds in a reachable region`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val local = SourceProofContext(scope, setOf(x, y, other), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(x to one, y to one), zero)),
        ))
        val partial = scope.condition.bound(x, one, upper = false)
        val receiver = partial.bound(y, zero, upper = false)
        val original = receiver.bound(other, one, upper = false)
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("sum")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = false)),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(y, upper = false)),
        )))
        val evidence = SourceEvidence(scope.copy(condition = original), SourceClaim.Refutation, proof)
        val policy = learning(local, wholeRegionsOnly = true, twoBoundsOnly = true)

        val incompatible = partial.bound(y, BigFraction.MINUS_ONE, upper = true)
        policy.retain(evidence) { visit, canReceive -> visit() && canReceive(incompatible) }
        assertNull(policy.find(receiver) { null })

        policy.retain(evidence) { visit, canReceive -> visit() && canReceive(partial) }
        assertNull(policy.find(partial) { null })
        val match = assertNotNull(policy.find(receiver) { null })
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(local.withLinearAuthority().atScope(match.evidence.scope)).verify(match.evidence))
    }

    @Test
    fun `a refutation with two numeric premises should keep its additional guard`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val local = SourceProofContext(scope, setOf(x, y, other, guard), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(x to one, y to one), zero), mapOf(0 to true)),
        ))
        val policy = learning(local, wholeRegionsOnly = true)
        val narrow = learning(local, wholeRegionsOnly = true, twoBoundsOnly = true)
        val whole = scope.condition.bound(x, one, upper = false).bound(y, zero, upper = false)
        val original = whole.pin(0, true).bound(other, one, upper = false)
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("sum")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = false)),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(y, upper = false)),
        )))
        val evidence = SourceEvidence(scope.copy(condition = original), SourceClaim.Refutation, proof)
        policy.retain(evidence)
        narrow.retain(evidence)

        assertNull(policy.find(whole) { null })
        assertNotNull(policy.find(whole.pin(0, true)) { null })
        assertNull(narrow.find(whole.pin(0, true)) { null })
    }

    @Test
    fun `a deferred unit should check its source only when requested`() {
        val local = SourceProofContext(scope, setOf(x, y), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
        ))
        val policy = learning(local)
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = true)),
        )))
        val original = scope.condition.bound(x, zero, upper = true).bound(y, one, upper = false)
        policy.retain(SourceEvidence(scope.copy(condition = original), SourceClaim.Refutation, proof))

        val unit = assertIs<LinearProofLearning.DeferredUnit>(
            policy.offer(scope.condition, allowUnit = true, deferUnits = true) { null })

        assertEquals(0L, policy.observations().getValue("numericalProofLearningInfeasibilityScopeWork"))
        assertNotNull(unit.check())
    }

    @Test
    fun `retaining a refutation should defer capture of cited row coefficients`() {
        val minus = BigFraction.MINUS_ONE
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("offset")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = true)),
        )))
        val original = scope.condition.bound(x, zero, upper = true).bound(y, one, upper = false)
        val work = listOf(false, true).map { wider ->
            val lower = if (wider) mapOf(x to minus, y to one) else mapOf(x to minus)
            val offset = if (wider) mapOf(y to minus) else emptyMap()
            val local = SourceProofContext(scope, setOf(x, y), mapOf(
                "lower" to SourcePremise(SourceInequality(lower, minus)),
                "offset" to SourcePremise(SourceInequality(offset, zero)),
            ))
            val policy = learning(local)
            policy.retain(SourceEvidence(scope.copy(condition = original), SourceClaim.Refutation, proof))
            policy.observations().getValue("numericalProofLearningInfeasibilityReductionWork")
        }

        assertEquals(work[0], work[1])
    }

    @Test
    fun `a reused cutoff proof should close only whole regions`() {
        val local = SourceProofContext(scope, setOf(x, y), emptyMap(), mapOf(x to one))
        val policy = learning(local)
        val stronger = scope.condition.bound(x, one, upper = false)
        val original = stronger.bound(y, zero, upper = true)
        val claim = SourceClaim.Bound(SourceValue.Rational(one))
        val proof = LinearPinnedObjective(SourceDerivation.Assumption(x, upper = false))
        policy.retain(SourceEvidence(scope.copy(condition = original), claim, proof))

        assertNull(policy.find(scope.condition) { one })
        assertNull(assertNotNull(policy.find(stronger) { one }).missing)

        assertNull(policy.find(scope.condition) { one })
    }

    @Test
    fun `an objective bound should be used only under a compatible incumbent cutoff`() {
        val local = SourceProofContext(scope, setOf(x, y),
            mapOf("lower" to SourcePremise(SourceInequality(mapOf(y to BigFraction.MINUS_ONE), zero))),
            mapOf(x to one, y to one))
        val policy = learning(local)
        val condition = scope.condition.bound(x, one, upper = false).bound(y, zero, upper = true)
        val claim = SourceClaim.Bound(SourceValue.Rational(one))
        val derivation = cutoffWithLowerPremise()
        policy.retain(SourceEvidence(scope.copy(condition = condition), claim, derivation))

        val region = scope.condition.bound(x, one, upper = false)
        val accepted = assertNotNull(policy.find(region) { one })

        assertEquals(claim, accepted.evidence.claim)
        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(local.withLinearAuthority().atScope(accepted.evidence.scope))
                .verify(accepted.evidence),
        )
        assertNull(policy.find(region) { BigFraction.ofLong(2) })
        assertNull(policy.find(region) { null })
    }

    @Test
    fun `cutoff retention should not pay for unused premise support`() {
        val z = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val condition = scope.condition.bound(x, one, upper = false).bound(y, zero, upper = true)
        val evidence = SourceEvidence(scope.copy(condition = condition), SourceClaim.Bound(SourceValue.Rational(one)),
            cutoffWithLowerPremise())
        val costs = listOf(listOf(y), listOf(y, z)).map { support ->
            val lower = SourceInequality(support.associateWith { BigFraction.MINUS_ONE }, zero)
            val local = SourceProofContext(scope, setOf(x, y, z), mapOf("lower" to SourcePremise(lower)),
                (support + x).associateWith { one })
            val policy = learning(local)

            policy.retain(evidence)

            assertEquals(1L, policy.observations().getValue("numericalProofLearningCutoffIndexedEntries"))
            policy.observations().getValue("numericalProofLearningCutoffReductionWork")
        }

        assertEquals(costs[0], costs[1])
    }

    private fun cutoffWithLowerPremise(): LinearPinnedObjective =
        LinearPinnedObjective(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = false)),
        )))

    @Test
    fun `a failed cutoff anchor should leave the candidate scope unscanned`() {
        val opening = scope.condition.bound(y, zero, upper = false)
        val local = SourceProofContext(scope.copy(condition = opening), setOf(x, y), emptyMap(), mapOf(x to one))
        val policy = learning(local)
        val original = opening.bound(x, one, upper = false).bound(y, one, upper = false)
        val proof = LinearPinnedObjective(SourceDerivation.Assumption(x, upper = false))
        policy.retain(SourceEvidence(local.scope.copy(condition = original),
            SourceClaim.Bound(SourceValue.Rational(one)), proof))
        val weak = opening.bound(x, zero, upper = false)
        val before = policy.observations().getValue("numericalProofLearningWork")

        assertNull(policy.find(weak, allowUnit = false) { one })

        val after = policy.observations().getValue("numericalProofLearningWork")
        assertEquals(4L, after - before)
    }

    @Test
    fun `a cancelled lookup should leave the checked proof available on resume`() {
        val local = SourceProofContext(scope, setOf(x, y), emptyMap(), mapOf(x to one))
        var cancelled = false
        val policy = learning(local, ExecutionControl { cancelled })
        val condition = scope.condition.bound(x, one, upper = false).bound(y, zero, upper = true)
        policy.retain(SourceEvidence(scope.copy(condition = condition), SourceClaim.Bound(SourceValue.Rational(one)),
            LinearPinnedObjective(SourceDerivation.Assumption(x, upper = false))))
        val region = scope.condition.bound(x, one, upper = false)

        cancelled = true
        assertNull(policy.find(region) { one })
        cancelled = false

        assertNotNull(policy.find(region) { one })
    }

    @Test
    fun `a learned cutoff proof should establish a weaker final objective bound`() {
        val local = SourceProofContext(scope, setOf(x, y), emptyMap(), mapOf(x to one))
        val policy = learning(local)
        val condition = scope.condition.bound(x, one, upper = false).bound(y, zero, upper = true)
        policy.retain(SourceEvidence(scope.copy(condition = condition), SourceClaim.Bound(SourceValue.Rational(one)),
            LinearPinnedObjective(SourceDerivation.Assumption(x, upper = false))))
        val match = assertNotNull(policy.find(scope.condition.bound(x, one, upper = false)) { zero })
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

        val match = assertNotNull(policy.find(scope.condition.bound(y, zero, upper = true)) { null })

        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(local.withLinearAuthority().atScope(match.evidence.scope)).verify(match.evidence))
    }

    private fun learning(
        local: SourceProofContext,
        stop: ExecutionControl = ExecutionControl.Never,
        wholeRegionsOnly: Boolean = false,
        twoBoundsOnly: Boolean = false,
    ): LinearProofLearning {
        val funding = SourceLpFunding(1_000_000L, 1_000_000L).also { it.grant(1_000_000L) }
        return LinearProofLearning(
            local, SourceLpBudget(funding = funding), funding, stop, wholeRegionsOnly, twoBoundsOnly,
        ) {}
    }

    @Test
    fun `an unchanged proof scope should skip searching source premises for implicit pins`() {
        val premises = mapOf(
            "x-low" to SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE), zero)),
            "x-high" to SourcePremise(SourceInequality(mapOf(x to one), zero)),
            "guarded" to SourcePremise(SourceInequality(mapOf(y to BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE), emptyMap(), mapOf(x to zero)),
        )
        val condition = scope.condition.bound(y, zero, upper = true)
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(one, SourceDerivation.Premise("guarded")),
            SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(y, upper = true)),
        )))
        val evidence = SourceEvidence(scope.copy(condition = condition), SourceClaim.Refutation, proof)
        val costs = listOf(premises, premises + ("unrelated" to SourcePremise(SourceInequality(mapOf(y to one), one))))
            .map { rows ->
                val policy = learning(SourceProofContext(scope, setOf(x, y), rows))
                policy.retain(evidence)
                policy.observations().getValue("numericalProofLearningWork")
            }

        assertEquals(costs.first(), costs.last())
    }
}
