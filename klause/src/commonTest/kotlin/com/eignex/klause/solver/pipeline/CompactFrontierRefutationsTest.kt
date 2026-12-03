package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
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
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRefutationImport
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class CompactFrontierRefutationsTest {
    private val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
    private val y = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
    private val branch = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
    private val scope = SourceScope(SourceRevision("compact-refutation", "exact-affine"))
    private val one = BigFraction.ONE
    private val zero = BigFraction.ZERO
    private val partial = scope.condition.bound(x, one, upper = false)
    private val required = partial.bound(y, zero, upper = false)
    private val producer = required.bound(branch, one, upper = false)
    private val differentProducer = required.bound(branch, zero, upper = true)
    private val receiver = required.bound(branch, BigFraction.MINUS_ONE, upper = true)
    private val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
        SourceDerivation.Combination.Term(one, SourceDerivation.Premise("sum")),
        SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(x, upper = false)),
        SourceDerivation.Combination.Term(one, SourceDerivation.Assumption(y, upper = false)),
    )))

    @Test
    fun `a producer should receive a verified import of the reduced refutation`() {
        val source = source()
        val learning = learning(source)
        val evidence = SourceEvidence(scope.copy(condition = producer), SourceClaim.Refutation, proof)

        val imported = assertNotNull(learning.establish(evidence))

        assertEquals(required, (imported.derivation as SourceRefutationImport).evidence.scope.condition)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority().atScope(evidence.scope), maximumDepth = 1)
                .verify(imported))
    }

    @Test
    fun `a compact refutation should close a different branch after both bounds hold`() {
        val source = source()
        val learning = learning(source)
        confirm(learning, required)

        assertNull(learning.find(partial))
        val learned = assertNotNull(learning.find(receiver))

        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority().atScope(learned.scope)).verify(learned))
    }

    @Test
    fun `a parent miss should allow a child to satisfy the second proof bound`() {
        val learning = learning(source())
        confirm(learning, required)
        assertNull(learning.find(partial))
        val epoch = learning.completeMiss
        assertEquals(1L, epoch)
        val tightened = CompactRefutation.Side.key(y, upper = false)

        val learned = learning.find(required, epoch, tightened)

        assertNotNull(learned)
    }

    @Test
    fun `a parent miss should allow a proof confirmed by another producer after that lookup`() {
        val learning = learning(source())
        val first = SourceEvidence(scope.copy(condition = producer), SourceClaim.Refutation, proof)
        learning.establish(first)
        learning.establish(first)
        assertNull(learning.find(required))
        val epoch = learning.completeMiss
        assertEquals(0L, epoch)
        learning.establish(SourceEvidence(scope.copy(condition = differentProducer), SourceClaim.Refutation, proof))
        val unrelated = CompactRefutation.Side.key(branch, upper = true)

        val learned = learning.find(receiver, epoch, unrelated)

        assertNotNull(learned)
    }

    @Test
    fun `a different unconfirmed proof should replace the pending refutation`() {
        val learning = learning(source())
        val stronger = producer.bound(y, one, upper = false)
        learning.establish(SourceEvidence(scope.copy(condition = producer), SourceClaim.Refutation, proof))
        learning.establish(SourceEvidence(scope.copy(condition = stronger), SourceClaim.Refutation, proof))
        learning.establish(SourceEvidence(scope.copy(condition = differentProducer), SourceClaim.Refutation, proof))

        assertNull(learning.find(receiver))
    }

    @Test
    fun `ordinary checked producers should confirm a refutation for a later receiver`() {
        val source = source()
        val learning = learning(source)
        val first = SourceEvidence(scope.copy(condition = producer), SourceClaim.Refutation, proof)
        val second = SourceEvidence(scope.copy(condition = differentProducer), SourceClaim.Refutation, proof)
        learning.retainChecked(first)
        assertNull(learning.find(receiver))

        learning.retainChecked(second)

        val learned = assertNotNull(learning.find(receiver))
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority().atScope(learned.scope)).verify(learned))
    }

    @Test
    fun `several matches after a parent miss should keep the full lookup order`() {
        val learning = learning(source())
        val tighterX = required.bound(x, BigFraction.ofLong(2L), upper = false)
        val tighterY = required.bound(y, one, upper = false)
        confirm(learning, tighterX)
        confirm(learning, required)
        assertNull(learning.find(partial))
        val epoch = learning.completeMiss
        confirm(learning, tighterY)
        val child = partial.bound(y, one, upper = false)

        val learned = assertNotNull(learning.find(child, epoch, CompactRefutation.Side.key(y, upper = false)))

        assertEquals(child, (learned.derivation as SourceRefutationImport).evidence.scope.condition)
    }

    @Test
    fun `a refutation should decline a producer guard beyond the root scope`() {
        val source = source(guarded = true)
        val learning = learning(source)
        val guardedProducer = producer.pin(0, true)
        learning.establish(SourceEvidence(scope.copy(condition = guardedProducer), SourceClaim.Refutation, proof))

        assertNull(learning.find(receiver))
    }

    @Test
    fun `a pinned integer premise should use the ordinary producer check`() {
        val source = SourceProofContext(scope, setOf(x, y, branch), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(x to one, y to one), zero),
                emptyMap(), mapOf(branch to one)),
        ))
        val pinned = producer.bound(branch, one, upper = true)
        val evidence = SourceEvidence(scope.copy(condition = pinned), SourceClaim.Refutation, proof)
        val learning = learning(source)

        assertNull(learning.establish(evidence))
    }

    @Test
    fun `an interrupted lookup should leave the refutation available for a later checked receiver`() {
        var stopped = false
        val learning = learning(source(), ExecutionControl { stopped })
        confirm(learning, required)

        stopped = true
        assertNull(learning.find(receiver))
        assertEquals(-1L, learning.completeMiss)
        stopped = false

        assertNotNull(learning.find(receiver))
    }

    private fun confirm(learning: CompactFrontierRefutations, condition: SourceCondition) {
        val above = condition.bound(branch, one, upper = false)
        val below = condition.bound(branch, zero, upper = true)
        learning.establish(SourceEvidence(scope.copy(condition = above), SourceClaim.Refutation, proof))
        learning.establish(SourceEvidence(scope.copy(condition = below), SourceClaim.Refutation, proof))
    }

    private fun source(guarded: Boolean = false): SourceProofContext {
        val coordinates = if (guarded) setOf(x, y, branch, SourceCoordinate(SourceCoordinate.Kind.Boolean, 0))
        else setOf(x, y, branch)
        val guard = if (guarded) mapOf(0 to true) else emptyMap()
        return SourceProofContext(scope, coordinates,
            mapOf("sum" to SourcePremise(SourceInequality(mapOf(x to one, y to one), zero), guard)))
    }

    private fun learning(
        source: SourceProofContext, stop: ExecutionControl = ExecutionControl.Never,
    ): CompactFrontierRefutations {
        val funding = SourceLpFunding(1_000_000L, 1_000_000L).also { it.grant(1_000_000L) }
        return CompactFrontierRefutations(source, SourceLpBudget(funding = funding), funding, stop)
    }
}
