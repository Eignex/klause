package com.eignex.klause.evidence

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solution.Sample
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SourceEvidenceVerifierImportTest {
    private val x = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
    private val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
    private val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
    private val revision = SourceRevision("original-source-sha256", "exact-affine-v1")
    private val scope = SourceScope(
        revision,
        objective = SourceObjective(
            "source-objective-sha256",
            ObjectiveSense.MINIMIZE,
        ),
    )
    private val lower = inequality(-1L, x to -1L)
    private val premises = mapOf("lower" to SourcePremise(lower))
    private val context = SourceProofContext(scope, setOf(x), premises, mapOf(x to BigFraction.ONE))

    @Test
    fun `a closed bound import should establish a weaker strict endpoint`() {
        val imported = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("lower"))
        val weaker = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ZERO, strict = true),
            SourceBoundImport(imported))

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(context).verify(weaker))
    }

    @Test
    fun `a closed bound import should reject strictness at the same endpoint`() {
        val imported = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("lower"))
        val strict = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE, strict = true),
            SourceBoundImport(imported))

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(strict))
    }

    @Test
    fun `bound import coverage should verify in either branch order`() {
        val first = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val second = SourceCoordinate(SourceCoordinate.Kind.Boolean, 1)
        val source = SourceProofContext(scope, setOf(x, first, second), premises, mapOf(x to BigFraction.ONE))
        val claim = SourceClaim.Bound(BigFraction.ONE)
        val leaf = SourceBoundImport(SourceEvidence(scope, claim, SourceDerivation.Premise("lower")))
        val deeper = SourceDerivation.BooleanSplit(second.id, leaf, leaf)

        for ((below, above) in listOf(leaf to deeper, deeper to leaf)) {
            val proof = SourceEvidence(scope, claim, SourceDerivation.BooleanSplit(first.id, below, above))

            assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source).verify(proof))
        }
    }

    @Test
    fun `refutation imports should cover an objective bound across integer splits`() {
        val split = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val contradiction = premise(-1L)
        val source = SourceProofContext(scope, setOf(x, split), mapOf("conflict" to contradiction),
            mapOf(x to BigFraction.ONE))
        val retained = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val leaf = SourceRefutationImport(retained)
        val proof = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE),
            SourceDerivation.IntegerSplit(split, BigFraction.ZERO, leaf, leaf))

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source).verify(proof))
    }

    @Test
    fun `a refutation import should reject bounds missing from the receiver scope`() {
        val retainedScope = scope.copy(condition = scope.condition.bound(x, BigFraction.ZERO, upper = true))
        val conflict = unitSum(SourceDerivation.Premise("lower"), SourceDerivation.Assumption(x, upper = true))
        val retained = SourceEvidence(retainedScope, SourceClaim.Refutation, conflict)

        assertIs<SourceEvidenceCheck.Rejected>(context.check(SourceClaim.Refutation, SourceRefutationImport(retained)))
    }

    @Test
    fun `imported bounds should be rechecked against original source premises`() {
        val claim = SourceClaim.Bound(BigFraction.ofLong(2))
        val imported = SourceEvidence(scope, claim, SourceDerivation.Premise("lower"))

        assertIs<SourceEvidenceCheck.Rejected>(context.check(claim, SourceDerivation.Import(imported)))
    }

    @Test
    fun `a neighborhood bound should not be imported into a weaker invocation`() {
        val neighborhood = scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ofLong(2))))
        val claim = SourceClaim.Bound(BigFraction.ofLong(2))
        val imported = SourceEvidence(neighborhood, claim, SourceDerivation.Assumption(x, upper = false))

        assertIs<SourceEvidenceCheck.Rejected>(context.check(claim, SourceDerivation.Import(imported)))
    }

    @Test
    fun `a justified unconditional bound should enter a stronger invocation`() {
        val conditioned = scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ofLong(2))))
        val context = SourceProofContext(conditioned, setOf(x), premises, mapOf(x to BigFraction.ONE))
        val claim = SourceClaim.Bound(BigFraction.ONE)
        val imported = SourceEvidence(scope, claim, SourceDerivation.Premise("lower"))

        assertEquals(SourceEvidenceCheck.Checked, context.check(claim, SourceDerivation.Import(imported)))
    }

    @Test
    fun `a conditional refutation should enter equal and stronger numeric scopes`() {
        val restricted = scope.copy(condition = SourceCondition(upper = mapOf(x to BigFraction.ZERO)))
        val proof = unitSum(SourceDerivation.Premise("lower"), SourceDerivation.Assumption(x, upper = true))
        val imported = SourceEvidence(restricted, SourceClaim.Refutation, proof)

        for (upper in listOf(BigFraction.ZERO, BigFraction.MINUS_ONE)) {
            val consumer = scope.copy(condition = SourceCondition(upper = mapOf(x to upper)))
            val source = SourceProofContext(consumer, setOf(x), premises)
            for (claim in listOf(SourceClaim.Refutation, SourceClaim.Bound(BigFraction.ofLong(2)),
                SourceClaim.Bound(BigFraction.ofLong(2), strict = true))) {
                assertEquals(SourceEvidenceCheck.Checked, source.check(claim, SourceDerivation.Import(imported)))
            }
        }
    }

    @Test
    fun `an imported refutation should require an objective scope for a bound`() {
        val unscoped = scope.copy(objective = null)
        val source = SourceProofContext(unscoped, setOf(x), mapOf(
            "conflict" to premise(-1L)))
        val refutation = SourceEvidence(unscoped, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))

        val checked = source.check(SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Import(refutation))

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `an imported refutation should not establish a witness or attainment`() {
        val source = SourceProofContext(scope, setOf(x), mapOf(
            "conflict" to premise(-1L)),
            mapOf(x to BigFraction.ONE))
        val refutation = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0),
            exactReals = listOf(BigFraction.ONE))

        for (claim in listOf(SourceClaim.Witness(sample),
            SourceClaim.Optimal(sample, SourceValue.Rational(BigFraction.ONE)))) {
            val checked = source.check(claim, SourceDerivation.Import(refutation))

            assertIs<SourceEvidenceCheck.Rejected>(checked)
        }
    }

    @Test
    fun `an unavailable refutation import should withhold objective bounds`() {
        val refutation = SourceEvidence(scope, SourceClaim.Refutation,
            SourceDerivation.Unavailable("contradiction not retained"))

        val checked = context.check(SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Import(refutation))

        assertIs<SourceEvidenceCheck.Unavailable>(checked)
    }

    @Test
    fun `a refutation should survive fresh checking after an unused restriction is removed`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val restricted = scope.copy(condition = SourceCondition(
            lower = mapOf(other to BigFraction.ONE), upper = mapOf(x to BigFraction.ZERO)))
        val proof = unitSum(SourceDerivation.Premise("lower"), SourceDerivation.Assumption(x, upper = true))
        val reduced = scope.copy(condition = SourceCondition(upper = mapOf(x to BigFraction.ZERO)))
        val original = SourceProofContext(restricted, setOf(x, other), premises)
        val consumer = SourceProofContext(reduced, setOf(x, other), premises)

        assertEquals(SourceEvidenceCheck.Checked, original.check(SourceClaim.Refutation, proof))
        assertEquals(SourceEvidenceCheck.Checked, consumer.check(SourceClaim.Refutation, proof))
    }

    @Test
    fun `fresh refutation checking should reject removal of an implicit integer activation restriction`() {
        val guarded = premise(-1L, pins = mapOf(integer to BigFraction.ZERO))
        val restricted = scope.copy(condition = SourceCondition(
            lower = mapOf(integer to BigFraction.ZERO), upper = mapOf(integer to BigFraction.ZERO)))
        val proof = SourceDerivation.Premise("guarded")
        val original = SourceProofContext(restricted, setOf(integer), mapOf("guarded" to guarded))
        val consumer = SourceProofContext(scope, setOf(integer), mapOf("guarded" to guarded))

        assertEquals(SourceEvidenceCheck.Checked, original.check(SourceClaim.Refutation, proof))
        assertIs<SourceEvidenceCheck.Rejected>(consumer.check(SourceClaim.Refutation, proof))
    }

    @Test
    fun `conditional refutation imports should reject weaker and unrelated numeric scopes`() {
        val restricted = scope.copy(condition = SourceCondition(upper = mapOf(x to BigFraction.ZERO)))
        val proof = unitSum(SourceDerivation.Premise("lower"), SourceDerivation.Assumption(x, upper = true))
        val imported = SourceEvidence(restricted, SourceClaim.Refutation, proof)
        val conditions = listOf(
            SourceCondition(),
            SourceCondition(upper = mapOf(x to BigFraction.ONE)),
            SourceCondition(lower = mapOf(x to BigFraction.ofLong(2))),
        )

        for (condition in conditions) {
            val consumer = scope.copy(condition = condition)
            val source = SourceProofContext(consumer, setOf(x), premises)
            for (claim in listOf(SourceClaim.Refutation, SourceClaim.Bound(BigFraction.ofLong(2)))) {
                assertIs<SourceEvidenceCheck.Rejected>(source.check(claim, SourceDerivation.Import(imported)))
            }
        }
    }

    @Test
    fun `refutation imports should reject changed source semantics and objectives`() {
        val contradiction = premise(-1L)
        val imported = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val consumers = listOf(
            scope.copy(revision = revision.copy(identity = "edited-source")),
            scope.copy(revision = revision.copy(semantics = "tolerance")),
            scope.copy(objective = checkNotNull(scope.objective).copy(identity = "edited-objective")),
            scope.copy(objective = checkNotNull(scope.objective).copy(sense = ObjectiveSense.MAXIMIZE)),
            scope.copy(objective = null),
        )

        for (consumer in consumers) {
            val source = SourceProofContext(consumer, setOf(x), mapOf("conflict" to contradiction))

            assertIs<SourceEvidenceCheck.Rejected>(
                source.check(SourceClaim.Refutation, SourceDerivation.Import(imported)),
            )
        }
    }

    @Test
    fun `refutation imports should recheck rows sharing the same premise identifier`() {
        val imported = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val changed = premise(0L)
        val source = SourceProofContext(scope, setOf(x), mapOf("conflict" to changed))
        for (claim in listOf(SourceClaim.Refutation, SourceClaim.Bound(BigFraction.ofLong(2)))) {
            assertIs<SourceEvidenceCheck.Rejected>(source.check(claim, SourceDerivation.Import(imported)))
        }
    }

    @Test
    fun `guarded refutation imports should reject retracted and opposite Boolean pins`() {
        val restricted = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val guarded = premise(-1L, guards = mapOf(0 to true))
        val imported = SourceEvidence(restricted, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))

        for (pins in listOf(emptyMap(), mapOf(0 to false))) {
            val consumer = scope.copy(condition = SourceCondition(bools = pins))
            val source = SourceProofContext(consumer, setOf(bool), mapOf("conflict" to guarded))

            assertIs<SourceEvidenceCheck.Rejected>(
                source.check(SourceClaim.Refutation, SourceDerivation.Import(imported)),
            )
        }
    }
}
