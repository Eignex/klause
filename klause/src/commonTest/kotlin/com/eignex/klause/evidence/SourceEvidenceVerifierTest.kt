package com.eignex.klause.evidence

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull

class SourceEvidenceVerifierTest {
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

    private fun workBudget(limit: Long): ExecutionControl {
        var used = 0L
        return ExecutionControl(Cancellation { used >= limit }, WorkMeter { units -> used += units })
    }

    @Test
    fun `premises should retain captured source order after external mutation`() {
        val upper = premise(2L, x to 1L)
        val original = linkedMapOf("lower" to SourcePremise(lower), "upper" to upper)
        val source = SourceProofContext(scope, setOf(x), original)
        val snapshot = source.premises as MutableMap<String, SourcePremise>

        original.clear()
        snapshot.clear()
        val visited = source.premises.toList()

        assertEquals(listOf("lower", "upper"), visited.map { it.first })
        assertEquals(listOf(lower, upper.inequality), visited.map { it.second.inequality })
        assertEquals(
            SourceEvidenceCheck.Checked,
            source.check(SourceClaim.Consequence(lower), SourceDerivation.Premise("lower")),
        )
    }

    @Test
    fun `inequality should retain captured coefficients after caller mutation`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val original = linkedMapOf(x to BigFraction.ONE, other to BigFraction.ZERO)
        val inequality = SourceInequality(original, BigFraction.ofLong(2))
        val snapshot = inequality.coefficients.toMutableMap()

        original.clear()
        original[other] = BigFraction.MINUS_ONE
        snapshot.clear()

        assertEquals(setOf(x), inequality.coefficients.keys)
        assertEquals(BigFraction.ONE, inequality.coefficient(x))
        assertNull(inequality.coefficient(other))
    }

    @Test
    fun `batched consequences should share one caller work budget`() {
        val evidence = SourceEvidence(scope, SourceClaim.Consequence(lower), SourceDerivation.Premise("lower"))

        val checks = SourceEvidenceVerifier(context)
            .verifyAll(listOf(evidence, evidence), workBudget(5L))

        assertEquals(SourceEvidenceCheck.Checked, checks.first())
        assertIs<SourceEvidenceCheck.Unavailable>(checks.last())
    }

    @Test
    fun `integer rounding should respect signs and strict endpoints`() {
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

            assertEquals(SourceEvidenceCheck.Checked, source.check(claim, proof))
        }
    }

    @Test
    fun `integer rounding should reject nonintegral activities`() {
        for ((coordinate, coefficient) in listOf(x to BigFraction.ONE,
            integer to BigFraction.ofLong(2).reciprocal())) {
            val source = SourceProofContext(scope, setOf(coordinate), mapOf("row" to SourcePremise(
                SourceInequality(mapOf(coordinate to coefficient), BigFraction.ofLong(2).reciprocal()))))
            val claim = SourceClaim.Consequence(SourceInequality(mapOf(coordinate to coefficient), BigFraction.ZERO))

            assertIs<SourceEvidenceCheck.Rejected>(
                source.check(claim, SourceDerivation.IntegerRounding(SourceDerivation.Premise("row"))),
            )
        }
    }

    @Test
    fun `rounding should not establish its source activation premise`() {
        val source = SourceProofContext(scope, setOf(integer, bool), mapOf("row" to SourcePremise(
            SourceInequality(mapOf(integer to BigFraction.ONE), BigFraction.ofLong(2).reciprocal()),
            mapOf(0 to true))))

        assertIs<SourceEvidenceCheck.Rejected>(
            source.check(
                SourceClaim.Consequence(inequality(0L, integer to 1L)),
                SourceDerivation.IntegerRounding(SourceDerivation.Premise("row")),
            ),
        )
    }

    @Test
    fun `integer premise pins should require integral declared integer coordinates`() {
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
    fun `exhaustive integer branches should establish only their own conditional premises`() {
        val rows = mapOf(
            "zero" to SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ZERO)),
            "one" to SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ONE)),
            "low" to premise(0L, integer to -1L),
            "high" to premise(1L, integer to 1L),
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

        assertEquals(SourceEvidenceCheck.Checked, context.check(SourceClaim.Bound(BigFraction.ONE), proof))
        assertIs<SourceEvidenceCheck.Rejected>(context.check(SourceClaim.Bound(BigFraction.ONE), wrong))
    }

    @Test
    fun `singleton integer bounds should establish a guard after exact integer rounding`() {
        for ((rhs, strict) in listOf(BigFraction.ofLong(2).reciprocal() to false, BigFraction.ONE to true)) {
            val rows = mapOf(
                "guarded" to SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ZERO)),
                "low" to premise(0L, integer to -1L),
                "high" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ONE), rhs, strict)),
            )
            val context = SourceProofContext(scope, setOf(x, integer), rows, mapOf(x to BigFraction.ONE))

            assertEquals(
                SourceEvidenceCheck.Checked,
                context.check(SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("guarded")),
            )
        }
    }

    @Test
    fun `conditional rows should not establish their own integer guards`() {
        val pin = mapOf(integer to BigFraction.ZERO)
        val rows = mapOf(
            "guarded" to SourcePremise(lower, emptyMap(), pin),
            "low" to premise(0L, integer to -1L),
            "high" to premise(0L, integer to 1L, pins = pin),
        )
        val context = SourceProofContext(scope, setOf(x, integer), rows, mapOf(x to BigFraction.ONE))

        assertIs<SourceEvidenceCheck.Rejected>(
            context.check(SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Premise("guarded")),
        )
    }

    @Test
    fun `stopping integer guard establishment should withhold proof authority`() {
        val rows = mapOf(
            "guarded" to SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ZERO)),
            "low" to premise(0L, integer to -1L),
            "high" to premise(0L, integer to 1L),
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
    fun `negative multipliers should not reverse an inequality`() {
        val proof = SourceDerivation.Combination(
            listOf(
                SourceDerivation.Combination.Term(BigFraction.MINUS_ONE, SourceDerivation.Premise("lower")),
            ),
        )

        assertIs<SourceEvidenceCheck.Rejected>(context.check(SourceClaim.Refutation, proof))
    }

    @Test
    fun `zero weight should not preserve strict contradiction`() {
        val context = SourceProofContext(scope, emptySet(), mapOf("strict" to premise(0L, strict = true)))
        val proof = SourceDerivation.Combination(
            listOf(
                SourceDerivation.Combination.Term(BigFraction.ZERO, SourceDerivation.Premise("strict")),
            ),
        )

        assertIs<SourceEvidenceCheck.Rejected>(context.check(SourceClaim.Refutation, proof))
    }

    @Test
    fun `Boolean coverage should check both guarded source branches`() {
        val impossible = inequality(-1L)
        val context = SourceProofContext(
            scope,
            setOf(bool),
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

        assertEquals(SourceEvidenceCheck.Checked, context.check(SourceClaim.Refutation, proof))
        assertIs<SourceEvidenceCheck.Rejected>(
            context.check(SourceClaim.Refutation, proof.copy(whenTrue = SourceDerivation.Premise("false"))),
        )
    }

    @Test
    fun `an unfinished branch should withhold whole source refutation`() {
        val context = SourceProofContext(
            scope,
            setOf(bool),
            mapOf(
                "false" to premise(-1L, guards = mapOf(0 to false)),
            ),
        )
        val proof = SourceDerivation.BooleanSplit(
            0,
            SourceDerivation.Premise("false"),
            SourceDerivation.Unavailable("unfinished branch"),
        )

        assertIs<SourceEvidenceCheck.Unavailable>(context.check(SourceClaim.Refutation, proof))
    }

    @Test
    fun `integer coverage should include adjacent integral alternatives`() {
        val half = BigFraction.of(bigIntOf(1), bigIntOf(2))
        val context = SourceProofContext(
            scope,
            setOf(integer),
            mapOf(
                "lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), half.negated())),
                "upper" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ONE), half)),
            ),
        )
        val below = unitSum(SourceDerivation.Premise("lower"), SourceDerivation.Assumption(integer, upper = true))
        val above = unitSum(SourceDerivation.Premise("upper"), SourceDerivation.Assumption(integer, upper = false))
        val proof = SourceDerivation.IntegerSplit(integer, BigFraction.ZERO, below, above)

        assertEquals(SourceEvidenceCheck.Checked, context.check(SourceClaim.Refutation, proof))
        assertIs<SourceEvidenceCheck.Rejected>(context.check(SourceClaim.Refutation, proof.copy(threshold = half)))
    }

    @Test
    fun `proof traversal should not reset its containing work budget through imports`() {
        val claim = SourceClaim.Bound(BigFraction.ONE)
        var evidence = SourceEvidence(scope, claim, SourceDerivation.Premise("lower"))
        repeat(5) { evidence = SourceEvidence(scope, claim, SourceDerivation.Import(evidence)) }

        assertIs<SourceEvidenceCheck.Unavailable>(SourceEvidenceVerifier(context).verify(evidence, workBudget(5L)))
    }

    @Test
    fun `large proof exceeding former fixed step cap should verify under caller work budget`() {
        val termCount = 50_500
        val weight = BigFraction.ofLong(termCount.toLong()).reciprocal()
        val terms = List(termCount) {
            SourceDerivation.Combination.Term(weight, SourceDerivation.Premise("lower"))
        }
        val evidence = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), SourceDerivation.Combination(terms))
        val verifier = SourceEvidenceVerifier(context)

        assertEquals(SourceEvidenceCheck.Checked, verifier.verify(evidence, workBudget(10_000_000L)))
        assertIs<SourceEvidenceCheck.Unavailable>(verifier.verify(evidence, workBudget(500L)))
    }

    @Test
    fun `deep integer split proof exceeding former depth cap should verify without stack overflow`() {
        val depth = 2_000
        val source = SourceProofContext(
            scope,
            setOf(integer),
            mapOf(
                "high" to premise(-depth.toLong(), integer to -1L),
                "low" to premise((depth - 1).toLong(), integer to 1L),
            ),
        )
        var proof: SourceDerivation = unitSum(
            SourceDerivation.Premise("low"),
            SourceDerivation.Assumption(integer, upper = false),
        )
        val belowLeaf = unitSum(
            SourceDerivation.Premise("high"),
            SourceDerivation.Assumption(integer, upper = true),
        )
        for (threshold in (depth - 1) downTo 0) {
            proof = SourceDerivation.IntegerSplit(integer, BigFraction.ofLong(threshold.toLong()), belowLeaf, proof)
        }
        val evidence = SourceEvidence(scope, SourceClaim.Refutation, proof)
        val verifier = SourceEvidenceVerifier(source)

        assertEquals(SourceEvidenceCheck.Checked, verifier.verify(evidence, workBudget(1_000_000L)))
        assertIs<SourceEvidenceCheck.Unavailable>(verifier.verify(evidence, workBudget(200L)))
    }

    @Test
    fun `deep nested combination and import chain should verify iteratively under caller budget`() {
        val depth = 500
        val claim = SourceClaim.Consequence(lower)
        var derivation: SourceDerivation = SourceDerivation.Premise("lower")
        repeat(depth) {
            val imported = SourceEvidence(scope, claim, derivation)
            derivation = SourceDerivation.Combination(
                listOf(SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Import(imported))),
            )
        }
        val evidence = SourceEvidence(scope, SourceClaim.Bound(BigFraction.ONE), derivation)
        val verifier = SourceEvidenceVerifier(context)

        assertEquals(SourceEvidenceCheck.Checked, verifier.verify(evidence, workBudget(1_000_000L)))
        assertIs<SourceEvidenceCheck.Unavailable>(verifier.verify(evidence, workBudget(100L)))
    }

    @Test
    fun `wide support and wide scalar combination should verify under caller work budget`() {
        val width = 64
        val coordinates = (0 until width).map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        val wideScalar = BigFraction.of(BIG_ONE shl 5000, BIG_ONE)
        val upper = SourceInequality(coordinates.associateWith { wideScalar }, wideScalar.negated())
        val lowerSum = SourceInequality(coordinates.associateWith { wideScalar.negated() }, BigFraction.ZERO)
        val source = SourceProofContext(
            scope,
            coordinates.toSet(),
            mapOf("upper" to SourcePremise(upper), "lower" to SourcePremise(lowerSum)),
        )
        val proof = unitSum(SourceDerivation.Premise("upper"), SourceDerivation.Premise("lower"))
        val evidence = SourceEvidence(scope, SourceClaim.Refutation, proof)
        val verifier = SourceEvidenceVerifier(source)

        assertEquals(SourceEvidenceCheck.Checked, verifier.verify(evidence, workBudget(1_000_000L)))
        assertIs<SourceEvidenceCheck.Unavailable>(verifier.verify(evidence, workBudget(100L)))
    }

    @Test
    fun `optimality should require the witness objective to equal the checked bound`() {
        val sample = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(2.0),
            exactReals = listOf(BigFraction.ofLong(2)),
        )

        assertIs<SourceEvidenceCheck.Rejected>(checkUnitOptimum(sample))
    }

    @Test
    fun `an attained original source bound should certify optimality`() {
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = listOf(BigFraction.ONE))

        assertEquals(SourceEvidenceCheck.Checked, checkUnitOptimum(sample))
    }

    private fun checkUnitOptimum(sample: Sample): SourceEvidenceCheck {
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
        return context.check(claim, proof)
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

        assertIs<SourceEvidenceCheck.Unavailable>(context.check(claim, SourceDerivation.Premise("lower")))
    }

    @Test
    fun `clause discharge should not hide a numeric neighborhood restriction`() {
        val context = SourceProofContext(
            scope,
            setOf(bool, x),
            mapOf(
                "false" to premise(-1L, guards = mapOf(0 to false)),
            ),
        )
        val conditional = scope.copy(
            condition = SourceCondition(
                bools = mapOf(0 to false),
                lower = mapOf(x to BigFraction.ONE),
            ),
        )
        val refutation = SourceEvidence(conditional, SourceClaim.Refutation, SourceDerivation.Premise("false"))

        assertIs<SourceEvidenceCheck.Rejected>(
            context.check(SourceClaim.Clause(mapOf(0 to true)), SourceDerivation.Discharge(refutation)),
        )
    }

    @Test
    fun `an imported forged source clause should be rejected`() {
        val context = SourceProofContext(
            scope,
            setOf(bool),
            mapOf(
                "true" to premise(1L, guards = mapOf(0 to true)),
            ),
        )
        val conditional = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val refutation = SourceEvidence(conditional, SourceClaim.Refutation, SourceDerivation.Premise("true"))
        val clause = SourceClaim.Clause(mapOf(0 to false))
        val imported = SourceEvidence(scope, clause, SourceDerivation.Discharge(refutation))

        assertIs<SourceEvidenceCheck.Rejected>(context.check(clause, SourceDerivation.Import(imported)))
    }

    @Test
    fun `an absent affine objective should not be interpreted as a constant objective`() {
        val context = SourceProofContext(scope, setOf(x), emptyMap())

        assertIs<SourceEvidenceCheck.Unavailable>(
            context.check(SourceClaim.Bound(BigFraction.ZERO), SourceDerivation.Combination(emptyList())),
        )
    }

    @Test
    fun `an explicitly declared constant affine objective should admit its constant bound`() {
        val context = SourceProofContext(scope, setOf(x), emptyMap(), objective = emptyMap())

        assertEquals(
            SourceEvidenceCheck.Checked,
            context.check(SourceClaim.Bound(BigFraction.ZERO), SourceDerivation.Combination(emptyList())),
        )
    }

    @Test
    fun `shared linear combination derivations should verify without exponential expansion`() {
        val upper = inequality(1L, x to 1L)
        val source = SourceProofContext(scope, setOf(x), mapOf("upper" to SourcePremise(upper)))
        val half = BigFraction.ofLong(2).reciprocal()
        var derivation: SourceDerivation = SourceDerivation.Premise("upper")
        repeat(30) {
            derivation = SourceDerivation.Combination(
                listOf(
                    SourceDerivation.Combination.Term(half, derivation),
                    SourceDerivation.Combination.Term(half, derivation),
                ),
            )
        }
        val evidence = SourceEvidence(scope, SourceClaim.Consequence(upper), derivation)

        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source).verify(evidence, workBudget(10_000L)))
    }

    @Test
    fun `discharging a wide Boolean clause should verify without quadratic map copies`() {
        val count = 10_000
        val coordinates = (0 until count).map { SourceCoordinate(SourceCoordinate.Kind.Boolean, it) }.toSet()
        val literals = (0 until count).associateWith { true }
        val negated = (0 until count).associateWith { false }
        val source = SourceProofContext(
            scope,
            coordinates,
            mapOf("conflict" to SourcePremise(inequality(-1L), negated)),
        )
        val conditional = scope.copy(condition = SourceCondition(bools = negated))
        val refutation = SourceEvidence(conditional, SourceClaim.Refutation, SourceDerivation.Premise("conflict"))
        val evidence = SourceEvidence(scope, SourceClaim.Clause(literals), SourceDerivation.Discharge(refutation))

        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source).verify(evidence, workBudget(100_000L)),
        )
    }

    @Test
    fun `establishing an integer guard with many Boolean pins and guarded premises should avoid repeated map copies`() {
        val count = 10_000
        val bools = (0 until count).associateWith { true }
        val coordinates = buildSet {
            add(x)
            add(integer)
            for (i in 0 until count) add(SourceCoordinate(SourceCoordinate.Kind.Boolean, i))
        }
        val rows = buildMap {
            put("guarded", SourcePremise(lower, emptyMap(), mapOf(integer to BigFraction.ZERO)))
            put("low", SourcePremise(inequality(0L, integer to -1L), mapOf(0 to true)))
            put("high", SourcePremise(inequality(0L, integer to 1L), mapOf(0 to true)))
            for (i in 1 until count) {
                put("p$i", SourcePremise(inequality(10L, integer to 1L), mapOf(i to true)))
            }
        }
        val conditioned = scope.copy(condition = SourceCondition(bools = bools))
        val source = SourceProofContext(conditioned, coordinates, rows, mapOf(x to BigFraction.ONE))
        val evidence = SourceEvidence(
            conditioned,
            SourceClaim.Bound(BigFraction.ONE),
            SourceDerivation.Premise("guarded"),
        )

        assertEquals(
            SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source).verify(evidence, workBudget(100_000L)),
        )
    }
}
