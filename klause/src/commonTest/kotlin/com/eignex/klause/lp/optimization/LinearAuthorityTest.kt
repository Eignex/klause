package com.eignex.klause.lp.optimization

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceInequality
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourcePremise
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.evidence.premise
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpRowPolicy
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

abstract class LinearAuthoritySources {
    protected val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
    protected val other = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
    protected val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)

    // One coordinate more than the small source LP admits.
    protected val reals = List(129) { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
    protected val scope = SourceScope(
        SourceRevision("affine-fixture", "exact-affine"),
        objective = SourceObjective("x", ObjectiveSense.MINIMIZE),
    )

    protected val summedSource = SourceProofContext(scope, setOf(real, other), mapOf(
        "sum" to premise(-3L, real to -1L, other to -1L),
        "x" to premise(0L, real to -1L),
        "y" to premise(0L, other to -1L),
    ), mapOf(real to BigFraction.ONE, other to BigFraction.ofLong(2)))
}

class LinearAuthorityTest : LinearAuthoritySources() {
    private fun realSource(vararg premises: Pair<String, SourcePremise>) =
        SourceProofContext(scope, setOf(real), mapOf(*premises), mapOf(real to BigFraction.ONE))

    @Test
    fun `an exact fallback should retain a stronger previous bound with its cut families`() {
        for (sense in ObjectiveSense.entries) {
            val active = scope.copy(objective = SourceObjective("x", sense))
            val previous = SourceEvidence(active,
                SourceClaim.Bound(if (sense == ObjectiveSense.MINIMIZE) BigFraction.ofLong(2) else BigFraction.ZERO),
                SourceDerivation.Premise("selected bound"))
            val weaker = SourceEvidence(active, SourceClaim.Bound(BigFraction.ONE),
                SourceDerivation.Premise("fallback bound"))
            val exact = LinearAuthorityResult(bound = weaker, split = integer to BigFraction.ZERO,
                cutBoundFamilies = setOf(CutFamily.SOURCE_ROUNDING))

            val retained = exact.retainingBound(previous, setOf(CutFamily.SOURCE_MIXED_ROUNDING))

            assertEquals(exact.copy(bound = previous, cutBoundFamilies = setOf(CutFamily.SOURCE_MIXED_ROUNDING)),
                retained)
        }
    }

    @Test
    fun `an exact fallback should keep its tighter bound and cut families`() {
        val previous = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE),
            SourceDerivation.Premise("previous bound"))
        val tighter = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ofLong(2)),
            SourceDerivation.Premise("fallback bound"))
        val exact = LinearAuthorityResult(bound = tighter, cutBoundFamilies = setOf(CutFamily.SOURCE_MIXED_ROUNDING))

        val retained = exact.retainingBound(previous, setOf(CutFamily.SOURCE_ROUNDING))

        assertEquals(exact, retained)
    }

    @Test
    fun `a refutation through an added premise should be rejected by the source without it`() {
        val half = BigFraction.ofLong(2).reciprocal()
        val source = SourceProofContext(scope, setOf(integer), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)), BigFraction.MINUS_ONE)),
        ), mapOf(integer to BigFraction.ONE))
        val conditioned = SourceProofContext(scope, source.coordinates, source.premises + ("improve" to
            SourcePremise(SourceInequality(mapOf(integer to BigFraction.ONE), half, strict = true))), source.objective)
        val evidence = SourceEvidence(scope, SourceClaim.Refutation, LinearPinnedRefutation(
            SourceDerivation.Combination(listOf(
                SourceDerivation.Combination.Term(half, SourceDerivation.Premise("lower")),
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("improve")),
            ))))

        conditioned.assertAccepts(evidence)
        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source.withLinearAuthority()).verify(evidence))
    }

    @Test
    fun `pinned refutation scope reduction should require complete Boolean substitution`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val source = SourceProofContext(scope, setOf(bool), mapOf("row" to premise(0L, bool to 1L)))
        val proof = LinearPinnedRefutation(SourceDerivation.Premise("row"))
        val complete = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val checked = SourceEvidence(complete, SourceClaim.Refutation, proof)

        source.atScope(complete).assertAccepts(checked)
        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source.withLinearAuthority()).verify(
            SourceEvidence(scope, SourceClaim.Refutation, proof)))
    }

    @Test
    fun `pinned refutation replay should recompute Boolean coefficients after a polarity change`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val complete = scope.copy(condition = SourceCondition(bools = mapOf(0 to false)))
        val source = SourceProofContext(complete, setOf(bool), mapOf("row" to premise(0L, bool to 1L)))
        val proof = LinearPinnedRefutation(SourceDerivation.Premise("row"))

        val check = SourceEvidenceVerifier(source.withLinearAuthority()).verify(
            SourceEvidence(complete, SourceClaim.Refutation, proof))

        assertIs<SourceEvidenceCheck.Rejected>(check)
    }

    @Test
    fun `pinned refutation imports should replay under stronger scopes with the original source checker`() {
        val source = SourceProofContext(scope, setOf(real), mapOf(
            "lower" to premise(-1L, real to -1L),
        )).withLinearAuthority()
        val restricted = scope.copy(condition = SourceCondition(upper = mapOf(real to BigFraction.ZERO)))
        val proof = LinearPinnedRefutation(SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Assumption(real, upper = true)),
        )))
        val imported = SourceEvidence(restricted, SourceClaim.Refutation, proof)
        val stronger = scope.copy(condition = SourceCondition(upper = mapOf(real to BigFraction.MINUS_ONE)))

        val check = SourceEvidenceVerifier(source.atScope(stronger)).verify(
            SourceEvidence(stronger, SourceClaim.Refutation, SourceDerivation.Import(imported)))

        assertEquals(SourceEvidenceCheck.Checked, check)
    }

    @Test
    fun `sparse refutations should lose authority after a scoped bound retracts`() {
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "left" to premise(0L, real to -1L),
            "right" to premise(0L, other to -1L),
            "sum" to premise(1L, real to 1L, other to 1L),
        ), mapOf(real to BigFraction.ONE))
        val restricted = source.atScope(scope.copy(condition = SourceCondition(
            lower = mapOf(real to BigFraction.ofLong(2)))))
        val budget = SourceLpBudget(maxOperations = 2)

        LinearAuthority(budget, retainLp = true).use { authority ->
            val evidence = assertNotNull(authority.advance(restricted, ExecutionControl.Never).evidence)
            assertEquals(SourceClaim.Refutation, evidence.claim)
            restricted.assertAccepts(evidence)
            val globalCheck = SourceEvidenceVerifier(source.withLinearAuthority()).verify(evidence)
            assertTrue(globalCheck != SourceEvidenceCheck.Checked)

            val retracted = authority.advance(source, ExecutionControl.Never)
            assertIs<SourceClaim.Optimal>(assertNotNull(retracted.evidence).claim)
        }
    }

    @Test
    fun `exhausted sparse conflict certification should leave the source undecided`() {
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "left" to premise(0L, real to -1L),
            "right" to premise(0L, other to -1L),
            "sum" to premise(-1L, real to 1L, other to 1L),
        ), mapOf(real to BigFraction.ONE))

        LinearAuthority(SourceLpBudget(maxOperations = 1), retainLp = true,
            guidancePolicy = SparseSourceLpPolicy(certificate = ReconstructionLimits(maxWork = 0L))).use { authority ->
            val result = authority.advance(source, ExecutionControl.Never)

            assertNull(result.evidence)
            assertNull(result.bound)
            assertTrue(result.relaxedPoint.isEmpty())
        }
    }

    @Test
    fun `sparse conflicts should retire when a contributing guarded row is disabled`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val source = SourceProofContext(scope, (reals + bool).toSet(), mapOf(
            "left" to premise(0L, real to -1L),
            "right" to premise(0L, other to -1L),
            "sum" to premise(-1L, real to 1L, other to 1L, guards = mapOf(0 to true)),
        ), mapOf(real to BigFraction.ONE))
        val enabled = source.atScope(scope.copy(condition = SourceCondition(bools = mapOf(0 to true))))
        val disabled = source.atScope(scope.copy(condition = SourceCondition(bools = mapOf(0 to false))))

        LinearAuthority(SourceLpBudget(maxOperations = 2), retainLp = true).use { authority ->
            val conflict = assertNotNull(authority.advance(enabled, ExecutionControl.Never).evidence)
            assertEquals(SourceClaim.Refutation, conflict.claim)
            val result = authority.advance(disabled, ExecutionControl.Never)

            val evidence = assertNotNull(result.evidence)
            assertIs<SourceClaim.Optimal>(evidence.claim)
            disabled.assertAccepts(evidence)
        }
    }

    @Test
    fun `compacted sparse refutations should lift either equality orientation to original premises`() {
        for (sign in listOf(BigFraction.ONE, BigFraction.MINUS_ONE)) {
            val coefficients = mapOf(real to sign, other to sign)
            val source = SourceProofContext(scope, reals.toSet(), mapOf(
                "first" to SourcePremise(SourceInequality(coefficients, sign.negated())),
                "opposite" to SourcePremise(SourceInequality(coefficients.mapValues { it.value.negated() }, sign)),
                "left" to premise(0L, real to -1L),
                "right" to premise(0L, other to -1L),
            ), mapOf(real to BigFraction.ONE))
            val shapes = ArrayList<LinearAuthorityLpShape>()

            LinearAuthority(SourceLpBudget(maxOperations = 1), shapes::add, retainLp = true,
                guidancePolicy = SparseSourceLpPolicy(rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES))
                .use { authority ->
                    val result = authority.advance(source, ExecutionControl.Never)

                    val evidence = assertNotNull(result.evidence)
                    assertEquals(SourceClaim.Refutation, evidence.claim)
                    source.assertAccepts(evidence)
                    assertEquals(1, shapes.single().rows)
                }
        }
    }

    @Test
    fun `compacted sparse bounds should lift either equality orientation to the original objective`() {
        for (sign in listOf(BigFraction.ONE, BigFraction.MINUS_ONE)) {
            val coefficients = mapOf(real to sign, other to sign)
            val source = SourceProofContext(scope, reals.toSet(), mapOf(
                "first" to SourcePremise(SourceInequality(coefficients, sign)),
                "opposite" to SourcePremise(SourceInequality(coefficients.mapValues { it.value.negated() },
                    sign.negated())),
                "left" to premise(0L, real to -1L),
                "right" to premise(0L, other to -1L),
            ), mapOf(real to BigFraction.ONE, other to BigFraction.ONE))

            LinearAuthority(SourceLpBudget(maxOperations = 1), retainLp = true,
                guidancePolicy = SparseSourceLpPolicy(rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES))
                .use { authority ->
                    val result = authority.advance(source, ExecutionControl.Never)

                    val evidence = assertNotNull(result.evidence)
                    val optimum = assertIs<SourceClaim.Optimal>(evidence.claim)
                    assertEquals(SourceValue.Rational(BigFraction.ONE), optimum.value)
                    source.assertAccepts(evidence)
                }
        }
    }

    @Test
    fun `enabled guarded equality templates should retain identity rows before sibling retraction`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val coefficients = mapOf(real to BigFraction.ONE, other to BigFraction.ONE)
        val source = SourceProofContext(scope, (reals + bool).toSet(), mapOf(
            "upper" to SourcePremise(SourceInequality(coefficients, BigFraction.ONE)),
            "guarded" to SourcePremise(SourceInequality(coefficients.mapValues { it.value.negated() },
                BigFraction.MINUS_ONE), guards = mapOf(0 to true)),
            "left" to premise(0L, real to -1L),
            "right" to premise(0L, other to -1L),
        ), coefficients)
        val shapes = ArrayList<LinearAuthorityLpShape>()

        LinearAuthority(SourceLpBudget(maxOperations = 2), shapes::add, retainLp = true,
            guidancePolicy = SparseSourceLpPolicy(rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES))
            .use { authority ->
                for (enabled in listOf(true, false)) {
                    val branch = source.atScope(scope.copy(condition = SourceCondition(bools = mapOf(0 to enabled))))
                    val result = authority.advance(branch, ExecutionControl.Never)

                    val evidence = assertNotNull(result.evidence)
                    val expected = if (enabled) BigFraction.ONE else BigFraction.ZERO
                    assertEquals(SourceValue.Rational(expected), assertIs<SourceClaim.Optimal>(evidence.claim).value)
                    branch.assertAccepts(evidence)
                }
                assertEquals(listOf(2, 2), shapes.map { it.rows })
            }
    }

    @Test
    fun `retained queries should reject absent affine authority after a zero objective`() {
        val source = SourceProofContext(scope, setOf(real), emptyMap(), emptyMap())
        val unavailable = SourceProofContext(scope, setOf(real), emptyMap())

        LinearAuthority(SourceLpBudget(), retainLp = true).use { authority ->
            assertNotNull(authority.check(source, ExecutionControl.Never).evidence)
            val result = authority.check(unavailable, ExecutionControl.Never)

            assertNull(result.evidence)
            assertNull(result.bound)
        }
    }

    @Test
    fun `retained branch bounds should match cold queries after sibling retraction`() {
        val source = summedSource
        val conditions = listOf(SourceCondition(),
            SourceCondition(upper = mapOf(real to BigFraction.ONE)),
            SourceCondition(lower = mapOf(real to BigFraction.ofLong(2))), SourceCondition())

        LinearAuthority(SourceLpBudget(), retainLp = true).use { retained ->
            for (condition in conditions) {
                val branch = source.atScope(scope.copy(condition = condition))
                val cold = LinearAuthority(SourceLpBudget()).use { it.check(branch, ExecutionControl.Never) }
                val result = retained.check(branch, ExecutionControl.Never)

                assertEquals(assertIs<SourceClaim.Optimal>(assertNotNull(cold.evidence).claim).value,
                    assertIs<SourceClaim.Optimal>(assertNotNull(result.evidence).claim).value)
                branch.assertAccepts(result.evidence)
            }
            assertTrue(retained.reuses > retained.preparations)
        }
    }

    @Test
    fun `conditional source rows should retract across retained sibling queries`() {
        val source = SourceProofContext(scope, setOf(integer, real, other), mapOf(
            "conditional" to premise(-3L, real to -1L, other to -1L, pins = mapOf(integer to BigFraction.ZERO)),
            "x" to premise(0L, real to -1L),
            "y" to premise(0L, other to -1L),
        ), mapOf(real to BigFraction.ONE, other to BigFraction.ofLong(2)))

        LinearAuthority(SourceLpBudget(), retainLp = true).use { retained ->
            for (pin in listOf(BigFraction.ZERO, BigFraction.ONE, BigFraction.ZERO)) {
                val condition = SourceCondition(lower = mapOf(integer to pin), upper = mapOf(integer to pin))
                val branch = source.atScope(scope.copy(condition = condition))
                val result = retained.check(branch, ExecutionControl.Never)

                assertEquals(SourceValue.Rational(if (pin.isZero) BigFraction.ofLong(3) else BigFraction.ZERO),
                    assertIs<SourceClaim.Optimal>(assertNotNull(result.evidence).claim).value)
                branch.assertAccepts(result.evidence)
            }
            assertTrue(retained.reuses > retained.preparations)
        }
    }

    @Test
    fun `retained objective replacement should not reuse a preceding bound`() {
        val source = realSource("lower" to premise(0L, real to -1L), "upper" to premise(3L, real to 1L))
        val changed = SourceProofContext(scope.copy(objective = SourceObjective("negative-x", ObjectiveSense.MINIMIZE)),
            source.coordinates, source.premises, mapOf(real to BigFraction.MINUS_ONE))

        LinearAuthority(SourceLpBudget(), retainLp = true).use { retained ->
            retained.check(source, ExecutionControl.Never)
            val result = retained.check(changed, ExecutionControl.Never)

            assertEquals(SourceValue.Rational(BigFraction.ofLong(-3)),
                assertIs<SourceClaim.Optimal>(assertNotNull(result.evidence).claim).value)
            changed.assertAccepts(result.evidence)
        }
    }

    @Test
    fun `free real objective should have a checked improving ray`() {
        val source = realSource()

        val result = LinearAuthority(SourceLpBudget()).check(source, ExecutionControl.Never)

        assertIs<SourceClaim.Ray>(assertNotNull(result.evidence).claim)
        source.assertAccepts(result.evidence)
    }

    @Test
    fun `strict positive real objective should have a checked unattained infimum`() {
        val source = realSource("positive" to premise(0L, real to -1L, strict = true))

        val result = LinearAuthority(SourceLpBudget()).check(source, ExecutionControl.Never)

        val claim = assertIs<SourceClaim.Limit>(assertNotNull(result.evidence).claim)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), claim.value)
        source.assertAccepts(result.evidence)
    }

    @Test
    fun `redundant coordinate bounds should admit a checked optimum within one operation`() {
        val coordinates = List(32) { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val premises = coordinates.flatMap { coordinate ->
            List(2) { copy ->
                listOf(
                    "lower-${coordinate.id}-$copy" to premise(0L, coordinate to -1L),
                    "upper-${coordinate.id}-$copy" to premise(1L, coordinate to 1L),
                )
            }.flatten()
        }.toMap()
        val source = SourceProofContext(scope, coordinates.toSet(), premises,
            coordinates.associateWith { BigFraction.ONE })

        val result = LinearAuthority(SourceLpBudget(maxOperations = 1)).check(source, ExecutionControl.Never)

        val claim = assertIs<SourceClaim.Optimal>(assertNotNull(result.evidence).claim)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), claim.value)
        source.assertAccepts(result.evidence)
    }

    @Test
    fun `scaled upper column side should preserve a maximized source objective`() {
        val source = SourceProofContext(scope.copy(objective = SourceObjective("x", ObjectiveSense.MAXIMIZE)),
            setOf(real), mapOf("upper" to premise(2L, real to 3L)),
            mapOf(real to BigFraction.ofLong(6)), objectiveConstant = BigFraction.ONE)

        val result = LinearAuthority(SourceLpBudget(maxOperations = 1)).check(source, ExecutionControl.Never)

        val claim = assertIs<SourceClaim.Optimal>(assertNotNull(result.evidence).claim)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(5)), claim.value)
        source.assertAccepts(result.evidence)
    }

    @Test
    fun `infeasible row over column sides should lift a checked source refutation`() {
        val source = SourceProofContext(scope, setOf(real, other), mapOf(
            "left" to premise(0L, real to -1L),
            "right" to premise(0L, other to -1L),
            "sum" to premise(-1L, real to 1L, other to 1L),
        ), mapOf(real to BigFraction.ONE))

        val result = LinearAuthority(SourceLpBudget(maxOperations = 1)).check(source, ExecutionControl.Never)

        assertEquals(SourceClaim.Refutation, assertNotNull(result.evidence).claim)
        source.assertAccepts(result.evidence)
    }

    @Test
    fun `integer strict positivity should ask traversal to split instead of claiming a real infimum`() {
        val source = SourceProofContext(
            scope,
            setOf(integer),
            mapOf(
                "positive" to premise(0L, integer to -1L, strict = true),
            ),
            mapOf(integer to BigFraction.ONE),
        )

        val result = LinearAuthority(SourceLpBudget()).check(source, ExecutionControl.Never)

        assertNull(result.evidence)
        assertNotNull(result.split)
        assertNotNull(result.bound)
    }

    @Test
    fun `contradictory source bounds should supply a checked refutation`() {
        val source = SourceProofContext(
            scope.copy(
                condition = SourceCondition(
                    lower = mapOf(real to BigFraction.ONE),
                    upper = mapOf(real to BigFraction.ZERO),
                ),
            ),
            setOf(real),
            emptyMap(),
            mapOf(real to BigFraction.ONE),
        )

        val result = LinearAuthority(SourceLpBudget()).check(source, ExecutionControl.Never)

        assertEquals(SourceClaim.Refutation, assertNotNull(result.evidence).claim)
        source.assertAccepts(result.evidence)
    }

    @Test
    fun `checked source bound should survive an incomplete strict feasibility check`() {
        val source = realSource("positive" to premise(0L, real to -1L, strict = true))

        val result = LinearAuthority(SourceLpBudget(maxOperations = 2)).check(source, ExecutionControl.Never)

        assertNull(result.evidence)
        assertNotNull(result.bound)
        source.assertAccepts(result.bound)
    }

    @Test
    fun `wide rational coordinates should preserve attainment beyond floating precision`() {
        val value = BigFraction.ofInteger(bigIntOf(27021597764222980L)) * BigFraction.ofLong(3).reciprocal()
        val source = realSource(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), value.negated())),
        )

        val result = LinearAuthority(SourceLpBudget()).check(source, ExecutionControl.Never)

        val optimum = assertIs<SourceClaim.Optimal>(assertNotNull(result.evidence).claim)
        assertEquals(SourceValue.Rational(value), optimum.value)
        assertEquals(value, assertNotNull(optimum.sample.exactReals).single())
    }

    @Test
    fun `Boolean objective substitution should retain the complete source objective`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val branch = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val source = SourceProofContext(
            branch,
            setOf(bool, real),
            mapOf(
                "lower" to premise(-1L, real to -1L, guards = mapOf(0 to true)),
            ),
            mapOf(bool to BigFraction.ofLong(2), real to BigFraction.ONE),
        )

        val result = LinearAuthority(SourceLpBudget()).check(source, ExecutionControl.Never)

        val optimum = assertIs<SourceClaim.Optimal>(assertNotNull(result.evidence).claim)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(3)), optimum.value)
        source.assertAccepts(result.evidence)
    }

    @Test
    fun `source objective identity change should invalidate retained linear evidence`() {
        val source = realSource("lower" to premise(-1L, real to -1L))
        val result = LinearAuthority(SourceLpBudget()).check(source, ExecutionControl.Never)
        val replacement = scope.copy(objective = SourceObjective("replacement", ObjectiveSense.MINIMIZE))
        val changed = SourceProofContext(
            replacement,
            source.coordinates,
            source.premises,
            source.objective,
        ).withLinearAuthority()

        val checked = SourceEvidenceVerifier(changed).verify(assertNotNull(result.evidence))

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `cancelled query preparation should charge only the visited source prefix`() {
        val source = realSource("lower" to premise(-1L, real to -1L), "upper" to premise(2L, real to 1L))
        val funding = SourceLpFunding(1000L, 1_000_000L).apply { grant(1000L) }
        val budget = SourceLpBudget(funding = funding)
        var polls = 0

        val result = LinearAuthority(budget, retainLp = true).use { authority ->
            authority.advance(source, ExecutionControl { ++polls >= 3 })
        }

        assertNull(result.evidence)
        assertNull(result.bound)
        assertEquals(0, budget.operations)
        assertTrue(budget.measuredPreparationWork in 1L..3L)
        assertEquals(budget.measuredPreparationWork, funding.spent)
    }
}
