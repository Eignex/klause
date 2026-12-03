package com.eignex.klause.solver.evidence

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull

class SourceEvidenceVerifierTest {
    private val x = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
    private val revision = SourceRevision("original-source-sha256", "exact-affine-v1")
    private val scope = SourceScope(
        revision,
        objective = SourceObjective(
            "source-objective-sha256",
            ObjectiveSense.MINIMIZE,
        ),
    )
    private val lower = SourceInequality(mapOf(x to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)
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
    fun `bound import coverage should preserve the original proof depth in either branch order`() {
        val first = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val second = SourceCoordinate(SourceCoordinate.Kind.Boolean, 1)
        val source = SourceProofContext(scope, setOf(x, first, second), premises, mapOf(x to BigFraction.ONE))
        val claim = SourceClaim.Bound(BigFraction.ONE)
        val leaf = SourceBoundImport(SourceEvidence(scope, claim, SourceDerivation.Premise("lower")))
        val deeper = SourceDerivation.BooleanSplit(second.id, leaf, leaf)

        for ((below, above) in listOf(leaf to deeper, deeper to leaf)) {
            val proof = SourceEvidence(scope, claim, SourceDerivation.BooleanSplit(first.id, below, above))

            assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source, maximumDepth = 4).verify(proof))
        }
    }

    @Test
    fun `a shallow bound import should preserve the depth limit of a later deeper import`() {
        val first = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val second = SourceCoordinate(SourceCoordinate.Kind.Boolean, 1)
        val source = SourceProofContext(scope, setOf(x, first, second), premises, mapOf(x to BigFraction.ONE))
        val claim = SourceClaim.Bound(BigFraction.ONE)
        val leaf = SourceBoundImport(SourceEvidence(scope, claim, SourceDerivation.Premise("lower")))
        val deeper = SourceDerivation.BooleanSplit(second.id, leaf, leaf)
        val proof = SourceEvidence(scope, claim, SourceDerivation.BooleanSplit(first.id, leaf, deeper))

        assertIs<SourceEvidenceCheck.Unavailable>(SourceEvidenceVerifier(source, maximumDepth = 3).verify(proof))
    }

    @Test
    fun `refutation imports should cover an objective bound at the original leaf depth`() {
        val split = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val contradiction = SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE))
        val source = SourceProofContext(scope, setOf(x, split), mapOf("conflict" to contradiction),
            mapOf(x to BigFraction.ONE))
        val retained = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val leaf = SourceRefutationImport(retained)
        val proof = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE),
            SourceDerivation.IntegerSplit(split, BigFraction.ZERO, leaf, leaf))

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source, maximumDepth = 3).verify(proof))
    }

    @Test
    fun `a refutation import should reject bounds missing from the receiver scope`() {
        val retainedScope = scope.copy(condition = scope.condition.bound(x, BigFraction.ZERO, upper = true))
        val conflict = SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Assumption(x, upper = true)),
        ))
        val retained = SourceEvidence(retainedScope, SourceClaim.Refutation, conflict)
        val imported = SourceEvidence(scope, SourceClaim.Refutation, SourceRefutationImport(retained))

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(imported))
    }

    @Test
    fun `context should reject an undeclared inequality coordinate`() {
        for (kind in SourceCoordinate.Kind.entries) {
            val undeclared = SourceCoordinate(kind, 1)
            val row = SourceInequality(mapOf(x to BigFraction.ONE, undeclared to BigFraction.ONE),
                BigFraction.ONE)

            assertFailsWith<IllegalArgumentException> {
                SourceProofContext(scope, setOf(x), mapOf("row" to SourcePremise(row)))
            }
        }
    }

    @Test
    fun `context should ignore zero coefficients outside declared coordinates`() {
        val undeclared = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val row = SourceInequality(mapOf(x to BigFraction.ONE, undeclared to BigFraction.ZERO),
            BigFraction.ONE)
        val source = SourceProofContext(scope, setOf(x), mapOf("row" to SourcePremise(row)))

        val checked = SourceEvidenceVerifier(source).verify(
            SourceEvidence(scope, SourceClaim.Consequence(row), SourceDerivation.Premise("row")))

        assertEquals(SourceEvidenceCheck.Checked, checked)
    }

    @Test
    fun `premise traversal should retain captured source order after external mutation`() {
        val upper = SourcePremise(SourceInequality(mapOf(x to BigFraction.ONE), BigFraction.ofLong(2)))
        val original = linkedMapOf("lower" to SourcePremise(lower), "upper" to upper)
        val source = SourceProofContext(scope, setOf(x), original)
        val snapshot = source.premises as MutableMap<String, SourcePremise>

        original.clear()
        snapshot.clear()
        val visited = mutableListOf<Pair<String, SourcePremise>>()
        source.forEachPremise { name, premise -> visited += name to premise }

        assertEquals(listOf("lower", "upper"), visited.map { it.first })
        assertEquals(listOf(lower, upper.inequality), visited.map { it.second.inequality })
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source).verify(
            SourceEvidence(scope, SourceClaim.Consequence(lower), SourceDerivation.Premise("lower"))))
    }

    @Test
    fun `singleton lookup should retain captured coefficients after caller mutation`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val original = linkedMapOf(x to BigFraction.ONE, other to BigFraction.ZERO)
        val inequality = SourceInequality(original, BigFraction.ofLong(2))
        val snapshot = inequality.coefficients.toMutableMap()

        original.clear()
        original[other] = BigFraction.MINUS_ONE
        snapshot.clear()

        assertEquals(x, inequality.singleCoordinate())
        assertEquals(BigFraction.ONE, inequality.coefficient(x))
        assertNull(inequality.coefficient(other))
    }

    @Test
    fun `batched consequences should share one proof allowance`() {
        val evidence = SourceEvidence(scope, SourceClaim.Consequence(lower), SourceDerivation.Premise("lower"))

        val checks = SourceEvidenceVerifier(context, maximumSteps = 4)
            .verifyAll(listOf(evidence, evidence), ExecutionControl.Never)

        assertEquals(SourceEvidenceCheck.Checked, checks.first())
        assertIs<SourceEvidenceCheck.Unavailable>(checks.last())
    }

    @Test
    fun `integer rounding should respect signs and strict endpoints`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val half = BigFraction.ofLong(2).reciprocal()
        val cases = listOf(
            Triple(half, false, BigFraction.ZERO),
            Triple(half.negated(), false, BigFraction.MINUS_ONE),
            Triple(BigFraction.ONE, true, BigFraction.ZERO),
            Triple(BigFraction.MINUS_ONE, true, BigFraction.ofLong(-2)),
            Triple(half, true, BigFraction.ZERO),
        )
        for ((rhs, strict, expected) in cases) {
            val source = SourceProofContext(scope, setOf(integer), mapOf("row" to SourcePremise(
                SourceInequality(mapOf(integer to BigFraction.ONE), rhs, strict))))
            val proof = SourceDerivation.IntegerRounding(SourceDerivation.Premise("row"))
            val claim = SourceClaim.Consequence(SourceInequality(mapOf(integer to BigFraction.ONE), expected))

            assertEquals(SourceEvidenceCheck.Checked,
                SourceEvidenceVerifier(source).verify(SourceEvidence(scope, claim, proof)))
        }
    }

    @Test
    fun `integer rounding should reject nonintegral activities`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        for ((coordinate, coefficient) in listOf(x to BigFraction.ONE,
            integer to BigFraction.ofLong(2).reciprocal())) {
            val source = SourceProofContext(scope, setOf(coordinate), mapOf("row" to SourcePremise(
                SourceInequality(mapOf(coordinate to coefficient), BigFraction.ofLong(2).reciprocal()))))
            val claim = SourceClaim.Consequence(SourceInequality(mapOf(coordinate to coefficient), BigFraction.ZERO))

            assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source).verify(SourceEvidence(scope,
                claim, SourceDerivation.IntegerRounding(SourceDerivation.Premise("row")))))
        }
    }

    @Test
    fun `rounding should not establish its source activation premise`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val source = SourceProofContext(scope, setOf(integer, bool), mapOf("row" to SourcePremise(
            SourceInequality(mapOf(integer to BigFraction.ONE), BigFraction.ofLong(2).reciprocal()),
            mapOf(0 to true))))
        val evidence = SourceEvidence(scope,
            SourceClaim.Consequence(SourceInequality(mapOf(integer to BigFraction.ONE), BigFraction.ZERO)),
            SourceDerivation.IntegerRounding(SourceDerivation.Premise("row")))

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source).verify(evidence))
    }

    @Test
    fun `integer premise pins should retain their captured source values`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val pins = mutableMapOf(integer to BigFraction.ONE)
        val premise = SourcePremise(lower, emptyMap(), pins)

        pins[integer] = BigFraction.ZERO

        assertEquals(mapOf(integer to BigFraction.ONE), premise.integerPins)
    }

    @Test
    fun `integer premise pins should require integral declared integer coordinates`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val invalid = listOf(
            mapOf(x to BigFraction.ONE),
            mapOf(integer to BigFraction.ofLong(2).reciprocal()),
            mapOf(SourceCoordinate(SourceCoordinate.Kind.Integer, 99) to BigFraction.ONE),
        )

        for (pins in invalid) {
            assertFailsWith<IllegalArgumentException> {
                SourceProofContext(
                    scope,
                    setOf(x, integer),
                    mapOf("guarded" to SourcePremise(lower, emptyMap(), pins)),
                )
            }
        }
    }

    @Test
    fun `an integer guarded premise should not establish an unconditioned bound`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val guarded = SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ONE))
        val context = SourceProofContext(
            scope,
            setOf(x, integer),
            mapOf("guarded" to guarded),
            mapOf(x to BigFraction.ONE),
        )
        val evidence = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("guarded"))

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `exhaustive integer branches should establish only their own conditional premises`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val rows = mapOf(
            "zero" to SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ZERO)),
            "one" to SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ONE)),
            "low" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "high" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ONE), BigFraction.ONE)),
        )
        val context = SourceProofContext(scope, setOf(x, integer), rows, mapOf(x to BigFraction.ONE))
        val proof = SourceDerivation.IntegerSplit(
            integer,
            BigFraction.ZERO,
            SourceDerivation.Premise("zero"),
            SourceDerivation.Premise("one"),
        )
        val wrong = SourceDerivation.IntegerSplit(
            integer,
            BigFraction.ZERO,
            SourceDerivation.Premise("one"),
            SourceDerivation.Premise("zero"),
        )

        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), proof),
            ),
        )
        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), wrong),
            ),
        )
    }

    @Test
    fun `singleton integer bounds should establish a guard after exact integer rounding`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        for ((rhs, strict) in listOf(BigFraction.ofLong(2).reciprocal() to false, BigFraction.ONE to true)) {
            val rows = mapOf(
                "guarded" to SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ZERO)),
                "low" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO)),
                "high" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ONE), rhs, strict)),
            )
            val context = SourceProofContext(scope, setOf(x, integer), rows, mapOf(x to BigFraction.ONE))
            val evidence = SourceEvidence(
                scope,
                SourceClaim.Bound(BigFraction.ONE),
                SourceDerivation.Premise("guarded"),
            )

            assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(context).verify(evidence))
        }
    }

    @Test
    fun `conditional rows should not establish their own integer guards`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val pin = mapOf(integer to BigFraction.ZERO)
        val rows = mapOf(
            "guarded" to SourcePremise(lower, emptyMap(), pin),
            "low" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "high" to SourcePremise(
                SourceInequality(mapOf(integer to BigFraction.ONE), BigFraction.ZERO),
                emptyMap(),
                pin,
            ),
        )
        val context = SourceProofContext(scope, setOf(x, integer), rows, mapOf(x to BigFraction.ONE))

        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("guarded")),
            ),
        )
    }

    @Test
    fun `stopping integer guard establishment should withhold proof authority`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val rows = mapOf(
            "guarded" to SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ZERO)),
            "low" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "high" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ONE), BigFraction.ZERO)),
        )
        val context = SourceProofContext(scope, setOf(x, integer), rows, mapOf(x to BigFraction.ONE))
        var polls = 0

        val checked = SourceEvidenceVerifier(context).verify(
            SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("guarded")),
            ExecutionControl { ++polls > 6 },
        )

        assertIs<SourceEvidenceCheck.Unavailable>(checked)
    }

    @Test
    fun `a cited original row should prove a bound in original objective units`() {
        val evidence = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("lower"))

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `stale foreign and changed invocation scopes should be rejected`() {
        val scopes = listOf(
            scope.copy(revision = revision.copy(identity = "stale")),
            scope.copy(revision = revision.copy(semantics = "tolerance")),
            scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ONE))),
            scope.copy(objective = checkNotNull(scope.objective).copy(identity = "foreign")),
            scope.copy(objective = checkNotNull(scope.objective).copy(sense = ObjectiveSense.MAXIMIZE)),
        )

        for (other in scopes) {
            val evidence = SourceEvidence(other, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("lower"))
            assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(evidence))
        }
    }

    @Test
    fun `an unrelated source row should not establish a bound`() {
        val evidence = SourceEvidence(
            scope,
            SourceClaim.Bound(BigFraction.ofLong(2)),
            SourceDerivation.Premise("lower"),
        )

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `an engine result without a derivation should withhold proof coverage`() {
        val evidence = SourceEvidence(
            scope,
            SourceClaim.Refutation,
            SourceDerivation.Unavailable("CAD coverage not captured"),
        )

        assertIs<SourceEvidenceCheck.Unavailable>(SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `negative multipliers should not reverse an inequality`() {
        val proof = SourceDerivation.Combination(
            listOf(
                SourceDerivation.Combination.Term(BigFraction.MINUS_ONE, SourceDerivation.Premise("lower")),
            ),
        )
        val evidence = SourceEvidence(scope, SourceClaim.Refutation, proof)

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `an exact Farkas combination should refute original premises`() {
        val upper = SourceInequality(mapOf(x to BigFraction.ONE), BigFraction.ZERO)
        val context = SourceProofContext(scope, setOf(x), premises + ("upper" to SourcePremise(upper)))
        val proof = SourceDerivation.Combination(
            listOf(
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("lower")),
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("upper")),
            ),
        )

        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Refutation, proof),
            ),
        )
    }

    @Test
    fun `zero weight should not preserve strict contradiction`() {
        val context = SourceProofContext(
            scope,
            emptySet(),
            mapOf(
                "strict" to SourcePremise(SourceInequality(emptyMap(), BigFraction.ZERO, strict = true)),
            ),
        )
        val proof = SourceDerivation.Combination(
            listOf(
                SourceDerivation.Combination.Term(BigFraction.ZERO, SourceDerivation.Premise("strict")),
            ),
        )

        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Refutation, proof),
            ),
        )
    }

    @Test
    fun `Boolean coverage should check both guarded source branches`() {
        val b = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val impossible = SourceInequality(emptyMap(), BigFraction.MINUS_ONE)
        val context = SourceProofContext(
            scope,
            setOf(b),
            mapOf(
                "false" to SourcePremise(impossible, mapOf(0 to false)),
                "true" to SourcePremise(impossible, mapOf(0 to true)),
            ),
        )
        val proof = SourceDerivation.BooleanSplit(
            0,
            SourceDerivation.Premise("false"),
            SourceDerivation.Premise("true"),
        )

        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Refutation, proof),
            ),
        )
        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Refutation, proof.copy(whenTrue = SourceDerivation.Premise("false"))),
            ),
        )
    }

    @Test
    fun `an unfinished branch should withhold whole source refutation`() {
        val b = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val context = SourceProofContext(
            scope,
            setOf(b),
            mapOf(
                "false" to SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE), mapOf(0 to false)),
            ),
        )
        val proof = SourceDerivation.BooleanSplit(
            0,
            SourceDerivation.Premise("false"),
            SourceDerivation.Unavailable("unfinished branch"),
        )

        assertIs<SourceEvidenceCheck.Unavailable>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Refutation, proof),
            ),
        )
    }

    @Test
    fun `integer coverage should include adjacent integral alternatives`() {
        val i = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val half = BigFraction.of(bigIntOf(1), bigIntOf(2))
        val context = SourceProofContext(
            scope,
            setOf(i),
            mapOf(
                "lower" to SourcePremise(SourceInequality(mapOf(i to BigFraction.MINUS_ONE), half.negated())),
                "upper" to SourcePremise(SourceInequality(mapOf(i to BigFraction.ONE), half)),
            ),
        )
        val below = SourceDerivation.Combination(
            listOf(
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("lower")),
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Assumption(i, upper = true)),
            ),
        )
        val above = SourceDerivation.Combination(
            listOf(
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("upper")),
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Assumption(i, upper = false)),
            ),
        )
        val proof = SourceDerivation.IntegerSplit(i, BigFraction.ZERO, below, above)

        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Refutation, proof),
            ),
        )
        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Refutation, proof.copy(threshold = half)),
            ),
        )
    }

    @Test
    fun `imported bounds should be rechecked against original source premises`() {
        val claim = SourceClaim.Bound(BigFraction.ofLong(2))
        val imported = SourceEvidence(scope, claim, SourceDerivation.Premise("lower"))
        val evidence = SourceEvidence(scope, claim, SourceDerivation.Import(imported))

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `a neighborhood bound should not be imported into a weaker invocation`() {
        val neighborhood = scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ofLong(2))))
        val claim = SourceClaim.Bound(BigFraction.ofLong(2))
        val imported = SourceEvidence(neighborhood, claim, SourceDerivation.Assumption(x, upper = false))

        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, claim, SourceDerivation.Import(imported)),
            ),
        )
    }

    @Test
    fun `a justified unconditional bound should enter a stronger invocation`() {
        val conditioned = scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ofLong(2))))
        val context = SourceProofContext(conditioned, setOf(x), premises, mapOf(x to BigFraction.ONE))
        val claim = SourceClaim.Bound(BigFraction.ONE)
        val imported = SourceEvidence(scope, claim, SourceDerivation.Premise("lower"))

        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(conditioned, claim, SourceDerivation.Import(imported)),
            ),
        )
    }

    @Test
    fun `a conditional refutation should enter equal and stronger numeric scopes`() {
        val restricted = scope.copy(condition = SourceCondition(upper = mapOf(x to BigFraction.ZERO)))
        val proof = SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Assumption(x, upper = true)),
        ))
        val imported = SourceEvidence(restricted, SourceClaim.Refutation, proof)

        for (upper in listOf(BigFraction.ZERO, BigFraction.MINUS_ONE)) {
            val consumer = scope.copy(condition = SourceCondition(upper = mapOf(x to upper)))
            val source = SourceProofContext(consumer, setOf(x), premises)
            for (claim in listOf(SourceClaim.Refutation, SourceClaim.Bound(BigFraction.ofLong(2)),
                SourceClaim.Bound(BigFraction.ofLong(2), strict = true))) {
                val evidence = SourceEvidence(consumer, claim, SourceDerivation.Import(imported))

                assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source).verify(evidence))
            }
        }
    }

    @Test
    fun `an imported refutation should require an objective scope for a bound`() {
        val unscoped = scope.copy(objective = null)
        val source = SourceProofContext(unscoped, setOf(x), mapOf(
            "conflict" to SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE))))
        val refutation = SourceEvidence(unscoped, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))

        val checked = SourceEvidenceVerifier(source).verify(SourceEvidence(unscoped,
            SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Import(refutation)))

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `an imported refutation should not establish a witness or attainment`() {
        val source = SourceProofContext(scope, setOf(x), mapOf(
            "conflict" to SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE))),
            mapOf(x to BigFraction.ONE))
        val refutation = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0),
            exactReals = listOf(BigFraction.ONE))

        for (claim in listOf(SourceClaim.Witness(sample),
            SourceClaim.Optimal(sample, SourceValue.Rational(BigFraction.ONE)))) {
            val checked = SourceEvidenceVerifier(source).verify(
                SourceEvidence(scope, claim, SourceDerivation.Import(refutation)))

            assertIs<SourceEvidenceCheck.Rejected>(checked)
        }
    }

    @Test
    fun `an unavailable refutation import should withhold objective bounds`() {
        val refutation = SourceEvidence(scope, SourceClaim.Refutation,
            SourceDerivation.Unavailable("contradiction not retained"))

        val checked = SourceEvidenceVerifier(context).verify(SourceEvidence(scope,
            SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Import(refutation)))

        assertIs<SourceEvidenceCheck.Unavailable>(checked)
    }

    @Test
    fun `a refutation should survive fresh checking after an unused restriction is removed`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val restricted = scope.copy(condition = SourceCondition(
            lower = mapOf(other to BigFraction.ONE), upper = mapOf(x to BigFraction.ZERO)))
        val proof = SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Assumption(x, upper = true)),
        ))
        val reduced = scope.copy(condition = SourceCondition(upper = mapOf(x to BigFraction.ZERO)))
        val original = SourceProofContext(restricted, setOf(x, other), premises)
        val consumer = SourceProofContext(reduced, setOf(x, other), premises)

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(original).verify(
            SourceEvidence(restricted, SourceClaim.Refutation, proof)))
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(consumer).verify(
            SourceEvidence(reduced, SourceClaim.Refutation, proof)))
    }

    @Test
    fun `fresh refutation checking should reject removal of an implicit integer activation restriction`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val guarded = SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE), emptyMap(),
            mapOf(integer to BigFraction.ZERO))
        val restricted = scope.copy(condition = SourceCondition(
            lower = mapOf(integer to BigFraction.ZERO), upper = mapOf(integer to BigFraction.ZERO)))
        val proof = SourceDerivation.Premise("guarded")
        val original = SourceProofContext(restricted, setOf(integer), mapOf("guarded" to guarded))
        val consumer = SourceProofContext(scope, setOf(integer), mapOf("guarded" to guarded))

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(original).verify(
            SourceEvidence(restricted, SourceClaim.Refutation, proof)))
        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(consumer).verify(
            SourceEvidence(scope, SourceClaim.Refutation, proof)))
    }

    @Test
    fun `conditional refutation imports should reject weaker and unrelated numeric scopes`() {
        val restricted = scope.copy(condition = SourceCondition(upper = mapOf(x to BigFraction.ZERO)))
        val proof = SourceDerivation.Combination(listOf(
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("lower")),
            SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Assumption(x, upper = true)),
        ))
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
                val evidence = SourceEvidence(consumer, claim, SourceDerivation.Import(imported))

                assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source).verify(evidence))
            }
        }
    }

    @Test
    fun `refutation imports should reject changed source semantics and objectives`() {
        val contradiction = SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE))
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
            val evidence = SourceEvidence(consumer, SourceClaim.Refutation, SourceDerivation.Import(imported))

            assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source).verify(evidence))
        }
    }

    @Test
    fun `refutation imports should recheck rows sharing the same premise identifier`() {
        val imported = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val changed = SourcePremise(SourceInequality(emptyMap(), BigFraction.ZERO))
        val source = SourceProofContext(scope, setOf(x), mapOf("conflict" to changed))
        for (claim in listOf(SourceClaim.Refutation, SourceClaim.Bound(BigFraction.ofLong(2)))) {
            val evidence = SourceEvidence(scope, claim, SourceDerivation.Import(imported))

            assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source).verify(evidence))
        }
    }

    @Test
    fun `guarded refutation imports should reject retracted and opposite Boolean pins`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val restricted = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val guarded = SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE), mapOf(0 to true))
        val imported = SourceEvidence(restricted, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))

        for (pins in listOf(emptyMap(), mapOf(0 to false))) {
            val consumer = scope.copy(condition = SourceCondition(bools = pins))
            val source = SourceProofContext(consumer, setOf(bool), mapOf("conflict" to guarded))
            val evidence = SourceEvidence(consumer, SourceClaim.Refutation, SourceDerivation.Import(imported))

            assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source).verify(evidence))
        }
    }

    @Test
    fun `refutation imports should recheck changed integer activation pins`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val restricted = scope.copy(condition = SourceCondition(
            lower = mapOf(integer to BigFraction.ZERO), upper = mapOf(integer to BigFraction.ZERO)))
        val changed = SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE), emptyMap(),
            mapOf(integer to BigFraction.ONE))
        val source = SourceProofContext(restricted, setOf(integer), mapOf("conflict" to changed))
        val imported = SourceEvidence(restricted, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val evidence = SourceEvidence(restricted, SourceClaim.Refutation, SourceDerivation.Import(imported))

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source).verify(evidence))
    }

    @Test
    fun `cancelled refutation import checking should remain unavailable`() {
        val contradiction = SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE))
        val source = SourceProofContext(scope, setOf(x), mapOf("conflict" to contradiction))
        val imported = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val evidence = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Import(imported))
        var polls = 0

        val result = SourceEvidenceVerifier(source).verify(evidence, ExecutionControl { ++polls > 3 })

        assertIs<SourceEvidenceCheck.Unavailable>(result)
    }

    @Test
    fun `an unsupported source checker should not certify a point or ray`() {
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = listOf(BigFraction.ONE))
        val claims = listOf(
            SourceClaim.Witness(sample) to SourceDerivation.SourceWitness,
            SourceClaim.Ray(sample, mapOf(x to BigFraction.MINUS_ONE)) to SourceDerivation.SourceRay,
        )

        for ((claim, proof) in claims) {
            assertIs<SourceEvidenceCheck.Unavailable>(
                SourceEvidenceVerifier(context).verify(
                    SourceEvidence(scope, claim, proof),
                ),
            )
        }
    }

    @Test
    fun `cancelled verification should not publish checked proof coverage`() {
        val evidence = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("lower"))

        assertIs<SourceEvidenceCheck.Unavailable>(
            SourceEvidenceVerifier(context).verify(
                evidence,
                ExecutionControl { true },
            ),
        )
    }

    @Test
    fun `proof traversal should not reset its containing allowance through imports`() {
        val claim = SourceClaim.Bound(BigFraction.ONE)
        var evidence = SourceEvidence(scope, claim, SourceDerivation.Premise("lower"))
        repeat(5) { evidence = SourceEvidence(scope, claim, SourceDerivation.Import(evidence)) }

        assertIs<SourceEvidenceCheck.Unavailable>(SourceEvidenceVerifier(context, maximumSteps = 5).verify(evidence))
    }

    @Test
    fun `optimality should require the witness objective to equal the checked bound`() {
        val sample = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(2.0),
            exactReals = listOf(BigFraction.ofLong(2)),
        )
        val checker = LinearSourceSemanticsChecker(setOf(x), premises.values.toList(), mapOf(x to BigFraction.ONE))
        val context = SourceProofContext(
            scope,
            setOf(x),
            premises,
            mapOf(x to BigFraction.ONE),
            semanticsChecker = checker,
        )
        val claim = SourceClaim.Optimal(sample, SourceValue.Rational(BigFraction.ONE))
        val proof = SourceDerivation.Optimum(SourceDerivation.SourceWitness, SourceDerivation.Premise("lower"))

        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, claim, proof),
            ),
        )
    }

    @Test
    fun `an attained original source bound should certify optimality`() {
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = listOf(BigFraction.ONE))
        val checker = LinearSourceSemanticsChecker(setOf(x), premises.values.toList(), mapOf(x to BigFraction.ONE))
        val context = SourceProofContext(
            scope,
            setOf(x),
            premises,
            mapOf(x to BigFraction.ONE),
            semanticsChecker = checker,
        )
        val claim = SourceClaim.Optimal(sample, SourceValue.Rational(BigFraction.ONE))
        val proof = SourceDerivation.Optimum(SourceDerivation.SourceWitness, SourceDerivation.Premise("lower"))

        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(context).verify(SourceEvidence(scope, claim, proof)),
        )
    }

    @Test
    fun `an unattained limit should require approach and nonattainment derivations`() {
        val sample = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(2.0),
            exactReals = listOf(BigFraction.ofLong(2)),
        )
        val claim = SourceClaim.Limit(sample, SourceValue.Rational(BigFraction.ONE))

        assertIs<SourceEvidenceCheck.Unavailable>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, claim, SourceDerivation.Premise("lower")),
            ),
        )
    }

    @Test
    fun `a malformed Boolean coverage coordinate should be rejected`() {
        val proof = SourceDerivation.BooleanSplit(
            -1,
            SourceDerivation.Premise("lower"),
            SourceDerivation.Premise("lower"),
        )

        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, SourceClaim.Refutation, proof),
            ),
        )
    }

    @Test
    fun `a checked conditional refutation should justify a source Boolean clause`() {
        val b = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val context = SourceProofContext(
            scope,
            setOf(b),
            mapOf(
                "false" to SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE), mapOf(0 to false)),
            ),
        )
        val conditional = scope.copy(condition = SourceCondition(bools = mapOf(0 to false)))
        val refutation = SourceEvidence(conditional, SourceClaim.Refutation, SourceDerivation.Premise("false"))
        val evidence = SourceEvidence(
            scope,
            SourceClaim.Clause(mapOf(0 to true)),
            SourceDerivation.Discharge(refutation),
        )

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `clause discharge should not hide a numeric neighborhood restriction`() {
        val b = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val context = SourceProofContext(
            scope,
            setOf(b, x),
            mapOf(
                "false" to SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE), mapOf(0 to false)),
            ),
        )
        val conditional = scope.copy(
            condition = SourceCondition(
                bools = mapOf(0 to false),
                lower = mapOf(x to BigFraction.ONE),
            ),
        )
        val refutation = SourceEvidence(conditional, SourceClaim.Refutation, SourceDerivation.Premise("false"))
        val evidence = SourceEvidence(
            scope,
            SourceClaim.Clause(mapOf(0 to true)),
            SourceDerivation.Discharge(refutation),
        )

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `an imported forged source clause should be rejected`() {
        val b = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val context = SourceProofContext(
            scope,
            setOf(b),
            mapOf(
                "true" to SourcePremise(SourceInequality(emptyMap(), BigFraction.ONE), mapOf(0 to true)),
            ),
        )
        val conditional = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val refutation = SourceEvidence(conditional, SourceClaim.Refutation, SourceDerivation.Premise("true"))
        val clause = SourceClaim.Clause(mapOf(0 to false))
        val imported = SourceEvidence(scope, clause, SourceDerivation.Discharge(refutation))

        assertIs<SourceEvidenceCheck.Rejected>(
            SourceEvidenceVerifier(context).verify(
                SourceEvidence(scope, clause, SourceDerivation.Import(imported)),
            ),
        )
    }

    @Test
    fun `an absent affine objective should not be interpreted as a constant objective`() {
        val context = SourceProofContext(scope, setOf(x), emptyMap())
        val evidence = SourceEvidence(
            scope,
            SourceClaim.Bound(BigFraction.ZERO),
            SourceDerivation.Combination(emptyList()),
        )

        assertIs<SourceEvidenceCheck.Unavailable>(SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `an explicitly declared constant affine objective should admit its constant bound`() {
        val context = SourceProofContext(scope, setOf(x), emptyMap(), objective = emptyMap())
        val evidence = SourceEvidence(
            scope,
            SourceClaim.Bound(BigFraction.ZERO),
            SourceDerivation.Combination(emptyList()),
        )

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(context).verify(evidence))
    }
}
