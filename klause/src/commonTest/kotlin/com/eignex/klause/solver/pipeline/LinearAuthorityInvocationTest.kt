package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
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
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.result.LinearOptimizationResult
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class LinearAuthorityInvocationTest : RuntimeInitializedTest() {
    private val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
    private val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
    private val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
    private val scope = SourceScope(
        SourceRevision("conditioned-linear", "exact-affine"),
        objective = SourceObjective("x", ObjectiveSense.MINIMIZE),
    )

    @Test
    fun `ordinary linear optimization should cross the former cumulative defaults`() {
        val source = SourceProofContext(scope, setOf(bool, real), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
            "guarded" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ofLong(-2)),
                mapOf(0 to true)),
        ), mapOf(real to BigFraction.ONE))
        val params = TheoryParams()
        val formerWork = 1_000_000_000L
        val formerAllocation = 512L * 1024L * 1024L

        for ((work, allocation) in listOf((formerWork - 1L) to 0L, 0L to (formerAllocation - 512L))) {
            val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
            funding.charge(work, allocation)

            val result = LinearAuthorityInvocation(source, params, funding = funding).use { it.run { _, _ -> } }

            assertEquals(TerminationReason.SearchExhausted, result.reason)
            assertEquals(SourceValue.Rational(BigFraction.ONE),
                assertIs<SourceClaim.Optimal>(result.terminal?.claim).value)
            assertTrue(funding.spent > formerWork || funding.allocated > formerAllocation)
        }
    }

    @Test
    fun `a caller limit should end an ordinary query without a renewed slice`() {
        val source = SourceProofContext(scope, setOf(real), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
        ), mapOf(real to BigFraction.ONE))

        for (params in listOf(TheoryParams(sourceLpWorkLimit = 1), TheoryParams(sourceLpOperations = 0))) {
            LinearAuthorityInvocation(source, params).use { invocation ->
                val result = invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }

                assertEquals(TerminationReason.BudgetExhausted, assertNotNull(result).reason)
                assertNull(result.terminal)
                assertEquals(0L, result.stats.smt.sourceLp.operations)
                assertEquals(result, invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> })
            }
        }
    }

    @Test
    fun `an unfunded coverage split should leave both alternatives unclaimed`() {
        val source = SourceProofContext(scope, setOf(bool, real), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
        ), mapOf(real to BigFraction.ONE))
        val params = TheoryParams(sourceLpAllocationLimit = 1023L)

        val result = LinearAuthorityInvocation(source, params).use { it.run { _, _ -> } }

        assertEquals(TerminationReason.BudgetExhausted, result.reason)
        assertNull(result.terminal)
        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(1L, stages["numericalRetainedNodes"])
        assertEquals(0L, stages["numericalFundedAllocation"])
    }

    @Test
    fun `a caller allocation refusal should precede sparse owner construction`() {
        val source = SourceProofContext(scope, setOf(real), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
        ), mapOf(real to BigFraction.ONE))
        val params = TheoryParams(sourceLpAllocationLimit = 1023L, sourceCuts = false)

        val result = LinearAuthorityInvocation(source, params, boundOrdered = true).use { it.run { _, _ -> } }

        assertEquals(TerminationReason.BudgetExhausted, result.reason)
        assertNull(result.terminal)
        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(0L, stages["numericalLpPreparations"])
        assertEquals(0L, stages["numericalFundedAllocation"])
    }

    @Test
    fun `a sparse allocation guard should leave the caller budget available`() {
        val source = SourceProofContext(scope, setOf(real), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
        ), mapOf(real to BigFraction.ONE))
        val params = TheoryParams(sourceCuts = false)
        val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
        val budget = SourceLpBudget(funding = funding)
        val safety = SparseSourceLpPolicy()
        val policy = safety.copy(preparation = safety.preparation.copy(allocation = 1023L))

        val result = LinearAuthority(budget, retainLp = true, guidancePolicy = policy).use { authority ->
            LinearAuthorityInvocation(source, params, borrowedAuthority = authority, boundOrdered = true).use {
                it.run { _, _ -> }
            }
        }

        assertEquals(TerminationReason.Unsupported, result.reason)
        assertNull(result.terminal)
        assertFalse(funding.exhausted)
        assertEquals(0L, funding.allocated)
    }

    @Test
    fun `an ordinary strict leaf should finish its certificate across a grant boundary`() {
        val source = SourceProofContext(scope, setOf(real), mapOf(
            "positive" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ZERO,
                strict = true)),
        ), mapOf(real to BigFraction.ONE))
        val params = TheoryParams(sourceLpWorkLimit = 100_000L)
        val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
        var admissions = 0L
        val budget = SourceLpBudget(funding = funding, onWork = {
            admissions += it.operations
            if (admissions == 2L && it.operations > 0L) funding.grant(0L)
        })

        val result = LinearAuthority(budget, retainLp = true).use { authority ->
            LinearAuthorityInvocation(source, params, borrowedAuthority = authority).use { it.run { _, _ -> } }
        }

        val terminal = assertNotNull(result.terminal)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), assertIs<SourceClaim.Limit>(terminal.claim).value)
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        assertTrue(admissions > 2L)
        assertFalse(funding.exhausted)
    }

    @Test
    fun `cancelling a paused sparse query should spend no further funding`() {
        val source = SourceProofContext(scope, setOf(real), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
        ), mapOf(real to BigFraction.ONE))
        val params = TheoryParams(sourceLpWorkLimit = 100_000L, sourceCuts = false)
        val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
        val budget = SourceLpBudget(funding = funding, onWork = {
            if (it.operations > 0L) funding.grant(0L)
        })

        LinearAuthority(budget, retainLp = true).use { authority ->
            LinearAuthorityInvocation(source, params, borrowedAuthority = authority, boundOrdered = true).use {
                assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> })
                val spent = funding.spent

                val result = it.runSlice(ExecutionControl { true }, Long.MAX_VALUE, -1) { _, _ -> }

                assertEquals(TerminationReason.Cancelled, assertNotNull(result).reason)
                assertNull(result.terminal)
                assertEquals(spent, funding.spent)
            }
        }
    }

    @Test
    fun `a checked root incumbent should survive a stop in numerical observation`() {
        val source = SourceProofContext(scope, setOf(integer), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE)),
        ), mapOf(integer to BigFraction.ONE))
        for (timeout in listOf(false, true)) {
            var observations = 0
            val stop = ExecutionControl { observations > 0 }
            val params = TheoryParams(sourceCuts = false,
                timeout = if (timeout) stop else ExecutionControl.Never,
                cancellation = if (timeout) ExecutionControl.Never else stop)

            val result = LinearAuthorityInvocation(source, params, boundOrdered = true,
                onNumericalFeedback = {
                    observations++
                }).use { it.run { _, _ -> } }

            val sample = assertNotNull(result.incumbent)
            assertEquals(1, observations)
            assertEquals(if (timeout) TerminationReason.Timeout else TerminationReason.Cancelled, result.reason)
            assertEquals(1L, sample.intValue(0))
            assertEquals(BigFraction.ONE, result.value)
            assertNull(result.terminal)
            assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source.withLinearAuthority()).verify(
                SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)))
        }
    }

    @Test
    fun `a checked incumbent dive should improve before breadth exhausts the decision grant`() {
        val columns = (0 until 12).map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        val rows = linkedMapOf<String, SourcePremise>()
        for (id in columns.indices) {
            rows["lower$id"] = SourcePremise(SourceInequality(mapOf(columns[id] to BigFraction.MINUS_ONE),
                BigFraction.ZERO))
            rows["upper$id"] = SourcePremise(SourceInequality(mapOf(columns[id] to BigFraction.ONE),
                BigFraction.ONE))
        }
        repeat(6) { group ->
            rows["group$group"] = SourcePremise(SourceInequality(mapOf(
                columns[group * 2] to BigFraction.ofLong(-2),
                columns[group * 2 + 1] to BigFraction.ofLong(-2)), BigFraction.MINUS_ONE))
        }
        val source = SourceProofContext(scope, columns.toSet(), rows, columns.associateWith { BigFraction.ONE })
        val standing = Sample(booleanArrayOf(), LongArray(12) { 1 })
        val results = listOf(false, true).map { guided ->
            LinearAuthorityInvocation(source, TheoryParams(maxDecisions = 6, sourceCuts = false),
                external = { standing }, boundOrdered = true, guideIncumbent = guided).use { it.run { _, _ -> } }
        }

        assertEquals(BigFraction.ofLong(12), results[0].value)
        assertEquals(BigFraction.ofLong(6), results[1].value)
        assertTrue((results[1].stats.smt.completeSearchStages?.get("numericalIncumbentFrontierRanks") ?: 0L) > 0)
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source.withLinearAuthority()).verify(
            SourceEvidence(source.scope,
                SourceClaim.Witness(assertNotNull(results[1].incumbent)),
                SourceDerivation.SourceWitness)))
    }

    @Test
    fun `a paid split should try closing a linked capacity before keeping it open`() {
        val alternative = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val replacement = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val excess = SourceCoordinate(SourceCoordinate.Kind.Real, 2)
        val zero = BigFraction.ZERO
        val one = BigFraction.ONE
        val negative = BigFraction.MINUS_ONE
        val two = BigFraction.ofLong(2)
        val three = BigFraction.ofLong(3)
        val integers = listOf(integer, alternative)
        val reals = listOf(real, replacement, excess)
        val rows = buildMap {
            for (column in integers + reals) {
                put("lower/$column", SourcePremise(SourceInequality(mapOf(column to negative), zero)))
            }
            for (column in integers) {
                put("upper/$column", SourcePremise(SourceInequality(mapOf(column to one), one)))
            }
            put("capacity", SourcePremise(SourceInequality(mapOf(real to one, integer to two.negated()), zero)))
            put("replacement", SourcePremise(SourceInequality(
                mapOf(replacement to one, alternative to two.negated()), zero)))
            put("demand", SourcePremise(SourceInequality(mapOf(real to negative, replacement to negative), negative)))
            put("link", SourcePremise(SourceInequality(mapOf(real to one, replacement to negative), one)))
        }
        val source = SourceProofContext(scope, (integers + reals).toSet(), rows,
            mapOf(integer to two, alternative to three, excess to one))
        val received = Sample(booleanArrayOf(), longArrayOf(1, 0), doubleArrayOf(1.0, 0.0, 10.0),
            exactReals = listOf(one, zero, BigFraction.ofLong(10)))
        var first: BigFraction? = null
        val stop = ExecutionControl { first != null }

        LinearAuthorityInvocation(source, TheoryParams(sourceIncumbentCompletion = true), external = { received },
            boundOrdered = true, cuts = false, capacityBranchGuidance = true).use { invocation ->
            invocation.runSlice(stop, Long.MAX_VALUE, -1) { sample, value ->
                if (sample !== received) first = value
            }
        }

        assertEquals(three, first)
    }

    @Test
    fun `automatic numerical reuse should check an offer for a saving linked exchange`() {
        for (replacementCost in listOf(2L, 4L)) {
            val (source, received) = capacityOffer(replacementCost)
            var imported = false
            val checked = mutableListOf<BigFraction>()
            LinearAuthorityInvocation(source, TheoryParams(), external = { received }, boundOrdered = true,
                onIncumbentImport = { imported = true }, automaticCapacityColumns = received.numIntVars,
                incumbentCompletionCheck = { _, value, _ ->
                    checked += value
                    true
                },
            ).use { invocation ->
                invocation.runSlice(ExecutionControl { imported }, Long.MAX_VALUE, 1_000) { _, _ -> }
            }

            assertEquals(if (replacementCost == 2L) listOf(BigFraction.ofLong(3)) else emptyList(), checked)
        }
    }

    @Test
    fun `automatic numerical reuse should preserve the values of an integral floating offer`() {
        val (source, received) = capacityOffer(replacementCost = 2L)
        val floating = received.copy(exactReals = null)
        var checked: Sample? = null
        var imported = false

        LinearAuthorityInvocation(source, TheoryParams(), external = { floating }, boundOrdered = true,
            automaticCapacityColumns = floating.numIntVars, onIncumbentImport = { imported = true },
            incumbentCompletionCheck = { sample, _, _ ->
                checked = sample
                true
            },
        ).use { invocation ->
            invocation.runSlice(ExecutionControl { imported }, Long.MAX_VALUE, 1_000) { _, _ -> }
        }

        assertEquals(received.exactReals, assertNotNull(checked).exactReals)
    }

    @Test
    fun `automatic numerical reuse should decline a fractional floating offer before checking`() {
        val (source, received) = capacityOffer(replacementCost = 2L)
        val floating = received.copy(reals = doubleArrayOf(1.0, 0.5, 3.0), exactReals = null)
        var checked = false

        LinearAuthorityInvocation(source, TheoryParams(), external = { floating }, boundOrdered = true,
            automaticCapacityColumns = floating.numIntVars, incumbentCompletionCheck = { _, _, _ ->
                checked = true
                true
            },
        ).use { invocation ->
            invocation.runSlice(ExecutionControl { checked }, Long.MAX_VALUE, 1_000) { _, _ -> }
        }

        assertFalse(checked)
    }

    @Test
    fun `a checked unused capacity can close with the objective bridge updated`() {
        val (source, received) = capacityOffer(replacementCost = 4L)
        val floating = received.copy(reals = doubleArrayOf(0.0, 0.0, 3.0), exactReals = null)
        for (publish in listOf(false, true)) {
            val checked = mutableListOf<BigFraction>()
            val emitted = mutableListOf<BigFraction>()
            LinearAuthorityInvocation(source, TheoryParams(), external = { floating }, boundOrdered = true,
                observeExternalIncumbents = true, automaticCapacityColumns = floating.numIntVars,
                incumbentCompletionCheck = { _, value, _ ->
                    checked += value
                    true
                },
                publishZeroLoadClosure = publish,
            ).use { invocation ->
                invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1_000) { _, value -> emitted += value }

                assertEquals(listOf(BigFraction.ofLong(3L), BigFraction.ZERO), checked)
                val receipt = invocation.stats.smt.completeSearchStages?.get("numericalExternalZeroLoadCandidateEmitted")
                assertEquals(1L.takeIf { publish }, receipt)
                if (publish) assertEquals(BigFraction.ZERO, emitted.firstOrNull())
            }
        }
    }

    @Test
    fun `a sparse closure can preserve fractional coordinates outside linked capacity admission`() {
        val (source, received) = capacityOffer(replacementCost = 4L, extraColumns = 95)
        val integers = received.ints.also { it[1] = 1 }
        val floating = received.copy(ints = integers, reals = doubleArrayOf(0.0, 0.5, 7.0), exactReals = null)
        val checked = mutableListOf<BigFraction>()

        LinearAuthorityInvocation(source, TheoryParams(), external = { floating }, boundOrdered = true,
            automaticCapacityColumns = floating.numIntVars, incumbentCompletionCheck = { sample, value, _ ->
                assertEquals(BigFraction.ofDouble(0.5), sample.exactReals?.get(1))
                checked += value
                true
            },
        ).use { invocation ->
            invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1_000) { _, _ -> }
        }

        assertEquals(listOf(BigFraction.ofLong(7L), BigFraction.ofLong(4L)), checked)
    }

    @Test
    fun `automatic numerical receipt should stop at the current turn allowance`() {
        val (source, received) = capacityOffer(replacementCost = 2L)
        var started = false
        LinearAuthorityInvocation(source, TheoryParams(), external = { received }, boundOrdered = true,
            observeExternalIncumbents = true, automaticCapacityColumns = received.numIntVars,
            incumbentCompletionCheck = check@{ _, _, stopping ->
                started = true
                repeat(200) {
                    if (stopping()) return@check false
                    stopping.charge(250L)
                }
                true
            },
        ).use { invocation ->
            invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 64) { _, _ -> }

            assertTrue(started)
            val stages = invocation.stats.smt.completeSearchStages.orEmpty()
            assertEquals(0L, stages["numericalExternalAutomaticCapacityImported"] ?: 0L)
            assertTrue(requireNotNull(stages["numericalFundedWork"]) <= 64 * LP_WORK_PER_NODE)
        }
    }

    @Test
    fun `an exhausted automatic source grant should withhold the ordinary offer`() {
        val (source, received) = capacityOffer(replacementCost = 2L)
        val work = 5_000L
        val funding = SourceLpFunding(work, Long.MAX_VALUE)
        var imports = 0

        LinearAuthorityInvocation(source, TheoryParams(), external = { received }, boundOrdered = true,
            funding = funding, onIncumbentImport = { imports++ }, automaticCapacityColumns = received.numIntVars,
            incumbentCompletionCheck = { _, _, checking ->
                checking.charge(work)
                true
            },
        ).use { invocation ->
            invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 64) { _, _ -> }
        }

        assertEquals(work, funding.spent)
        assertEquals(0, imports)
    }

    @Test
    fun `an expired applicability probe should defer the ordinary offer`() {
        val (source, received) = capacityOffer(replacementCost = 2L)
        val clock = TestTimeSource()
        val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE)
        var imports = 0
        var expire = true
        val turn = ExecutionControl {
            if (expire && funding.spent > 0L) {
                expire = false
                clock += 2.milliseconds
            }
            false
        }

        LinearAuthorityInvocation(source, TheoryParams(), external = { received }, boundOrdered = true,
            funding = funding, onIncumbentImport = { imports++ }, automaticCapacityColumns = received.numIntVars,
            incumbentCompletionCheck = { _, _, _ -> true }, clock = clock,
        ).use { invocation ->
            invocation.runSlice(turn, 1, 1_000) { _, _ -> }
            assertEquals(0, imports)

            invocation.runSlice(turn, 1, 1_000) { _, _ -> }
            assertEquals(1, imports)
        }
    }

    private fun capacityOffer(replacementCost: Long, extraColumns: Int = 0): Pair<SourceProofContext, Sample> {
        val alternative = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val replacement = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val objective = SourceCoordinate(SourceCoordinate.Kind.Real, 2)
        val zero = BigFraction.ZERO
        val one = BigFraction.ONE
        val negative = BigFraction.MINUS_ONE
        val three = BigFraction.ofLong(3)
        val integers = LongArray(2 + extraColumns).also { it[0] = 1L }
        val received = Sample(booleanArrayOf(), integers, doubleArrayOf(1.0, 0.0, 3.0),
            exactReals = listOf(one, zero, three))

        val costs = mapOf(integer to three, alternative to BigFraction.ofLong(replacementCost), objective to negative)
        val rows = mapOf(
            "active" to SourcePremise(SourceInequality(mapOf(real to one, integer to negative), zero)),
            "replacement" to SourcePremise(
                SourceInequality(mapOf(replacement to one, alternative to negative), zero)),
            "link" to SourcePremise(SourceInequality(mapOf(real to one, replacement to negative), one)),
            "cost" to SourcePremise(SourceInequality(costs, zero)),
            "reverseCost" to SourcePremise(SourceInequality(costs.mapValues { it.value.negated() }, zero)),
        )
        val additional = (2 until 2 + extraColumns).map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        val source = SourceProofContext(scope, setOf(integer, alternative, real, replacement, objective) + additional,
            rows, mapOf(objective to one))
        return source to received
    }

    @Test
    fun `a checked global relaxation bound should close the declared gap before integer branching`() {
        for (sense in ObjectiveSense.entries) {
            val sign = if (sense == ObjectiveSense.MINIMIZE) BigFraction.ONE else BigFraction.MINUS_ONE
            val semantics = SourceSemantics(SourceFormat.IR,
                feasibilityTolerance = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(1000))),
                optimalityTolerance = OptimalityTolerance(SemanticRational.ONE)).resolve()
            val source = SourceProofContext(scope.copy(objective = SourceObjective("gap", sense)), setOf(integer),
                mapOf("lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)),
                    BigFraction.MINUS_ONE))), mapOf(integer to sign), semantics = semantics)
            val point = Sample(booleanArrayOf(), longArrayOf(1))

            val result = LinearAuthorityInvocation(source, TheoryParams(sourceCuts = false), external = { point })
                .use { it.run { _, _ -> } }

            assertTrue(result.gapClosed)
            assertNull(result.terminal)
            assertEquals(sign, result.value)
            val bound = assertIs<SourceClaim.Bound>(assertNotNull(result.bound).claim)
            assertEquals(sign * BigFraction.ofLong(2).reciprocal(), assertIs<SourceValue.Rational>(bound.value).value)
            assertEquals(0L, result.stats.openTheory.openTheoryDecisions)
        }
    }

    @Test
    fun `an attained bound should retain exact optimum authority under a positive gap`() {
        val semantics = SourceSemantics(SourceFormat.IR,
            feasibilityTolerance = SourceTolerance(SemanticRational.ONE),
            optimalityTolerance = OptimalityTolerance(SemanticRational.ONE)).resolve()
        val source = SourceProofContext(scope, setOf(integer),
            mapOf("lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE))), mapOf(integer to BigFraction.ONE), semantics = semantics)

        val result = LinearAuthorityInvocation(source, TheoryParams(sourceCuts = false),
            external = { Sample(booleanArrayOf(), longArrayOf(1)) }).use { it.run { _, _ -> } }

        assertEquals(false, result.gapClosed)
        assertIs<SourceClaim.Optimal>(assertNotNull(result.terminal).claim)
        assertEquals(BigFraction.ONE, result.value)
    }

    @Test
    fun `a source with positive feasibility tolerance should skip frontier refutation learning`() {
        val semantics = SourceSemantics(SourceFormat.IR,
            feasibilityTolerance = SourceTolerance(SemanticRational.ONE)).resolve()
        val envelope = EffectiveSourceSemantics(semantics.declared,
            semantics.effective.copy(feasibilityTolerance = SourceTolerance()), usesFeasibilityEnvelope = true)
        for (interpretation in listOf(semantics, envelope)) {
            val source = SourceProofContext(scope, setOf(integer),
                mapOf("lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE),
                    BigFraction.MINUS_ONE))), mapOf(integer to BigFraction.ONE), semantics = interpretation)

            val result = LinearAuthorityInvocation(source, TheoryParams(), boundOrdered = true,
                proofLearning = SourceProofLearning.Automatic).use { it.run { _, _ -> } }

            assertNull(assertNotNull(result.stats.smt.completeSearchStages)["numericalProofLearningWork"])
        }
    }

    @Test
    fun `an exact source should finish integer optimization without applying its declared gap`() {
        val semantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = SourceTolerance(),
            optimalityTolerance = OptimalityTolerance(SemanticRational.ONE)).resolve()
        val source = SourceProofContext(scope, setOf(integer),
            mapOf("lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)),
                BigFraction.MINUS_ONE))), mapOf(integer to BigFraction.ONE), semantics = semantics)

        val result = LinearAuthorityInvocation(source, TheoryParams(sourceCuts = false),
            external = { Sample(booleanArrayOf(), longArrayOf(1)) }).use { it.run { _, _ -> } }

        assertEquals(false, result.gapClosed)
        assertIs<SourceClaim.Optimal>(assertNotNull(result.terminal).claim)
        assertEquals(BigFraction.ONE, result.value)
    }

    @Test
    fun `a numerical companion should apply the mapped gap in working objective units`() {
        val source = SourceProofContext(scope, setOf(integer),
            mapOf("lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)),
                BigFraction.MINUS_ONE))), mapOf(integer to BigFraction.ONE))
        val policy = OptimalityTolerance(relative = SemanticRational.of(bigIntOf(1), bigIntOf(10)))
        val gap = OptimalityGap(policy, scale = BigFraction.ofLong(10), offset = BigFraction.ofLong(90))
        val result = LinearAuthorityInvocation(source, TheoryParams(sourceCuts = false), boundOrdered = true,
            external = { Sample(booleanArrayOf(), longArrayOf(1)) }, gap = gap, useSourceGap = false)
            .use { it.run { _, _ -> } }
        val authority = LinearOptimizationResult(source.scope, result.terminal,
            result.bound, result.incumbent, result.value, result.reason, result.stats, gapClosed = result.gapClosed)

        val completed = finiteNumericalCompletion(authority, source, ExecutionControl.Never, gap)

        assertEquals(0.5, assertIs<MinimizeResult.Optimal>(completed).gapBound)
        assertEquals(1.0, completed.objective)
    }

    @Test
    fun `a paid root relaxation should supply advisory guidance to its captured context`() {
        val source = SourceProofContext(scope, setOf(integer), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)),
                BigFraction.MINUS_ONE)),
            "upper" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ONE), BigFraction.ONE)),
        ), mapOf(integer to BigFraction.ONE))
        val guidance = LinearRepairGuidance()

        val result = LinearAuthorityInvocation(source, TheoryParams(sourceCuts = false), boundOrdered = true,
            repairGuidance = guidance).use { it.run { _, _ -> } }

        assertEquals(0.5, assertNotNull(guidance.find(source)).integer(0))
        assertEquals(1L, result.stats.smt.completeSearchStages?.get("numericalRepairGuidancePublished"))
    }

    @Test
    fun `an advisory discrete seed should reach the retained bound consumer after checked completion`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val source = SourceProofContext(scope, setOf(integer, real), mapOf(
            "integer-lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE),
                BigFraction.ZERO)),
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.ofLong(-3),
                integer to BigFraction.ONE), BigFraction.ZERO)),
            "upper" to SourcePremise(SourceInequality(mapOf(real to BigFraction.ofLong(3),
                integer to BigFraction.MINUS_ONE), BigFraction.ZERO)),
        ), mapOf(real to BigFraction.ONE))
        val seed = Sample(booleanArrayOf(), longArrayOf(1), doubleArrayOf(0.333))
        val events = mutableListOf<String>()
        val accepted = mutableListOf<Sample>()

        val result = LinearAuthorityInvocation(source, TheoryParams(sourceIncumbentCompletion = true),
            external = { seed }, boundOrdered = true,
            onIncumbentImport = { events += "import" }, onIncumbentUse = { events += "use" }).use {
            it.run { sample, _ -> accepted += sample }
        }

        assertEquals(listOf("import", "use"), events)
        assertEquals(listOf(third), accepted.first().exactReals)
        assertEquals(1L, result.stats.smt.completeSearchStages?.get("numericalExternalCompletionChecked"))
    }

    @Test
    fun `external admission should distinguish missing exact coordinates from rejected points`() {
        val source = SourceProofContext(scope, setOf(real), mapOf(
            "upper" to SourcePremise(SourceInequality(mapOf(real to BigFraction.ONE), BigFraction.ZERO)),
        ), mapOf(real to BigFraction.ONE))
        for ((exact, stage) in listOf(null to "MissingExactReals", listOf(BigFraction.ONE) to "PointRejected")) {
            val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = exact)
            val result = LinearAuthorityInvocation(source, TheoryParams(sourceLpWorkLimit = 0),
                external = { point }, observeExternalIncumbents = true).use { it.run { _, _ -> } }

            assertEquals(1L, result.stats.smt.completeSearchStages?.get("numericalExternal$stage"))
            assertNull(result.incumbent)
        }
    }

    @Test
    fun `an accepted external incumbent should reach the retained bound consumer`() {
        val source = SourceProofContext(scope, setOf(real), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "upper" to SourcePremise(SourceInequality(mapOf(real to BigFraction.ONE), BigFraction.ofLong(2))),
        ), mapOf(real to BigFraction.ONE))
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = listOf(BigFraction.ONE))
        val events = mutableListOf<String>()

        LinearAuthorityInvocation(source, TheoryParams(), external = { point }, boundOrdered = true,
            onIncumbentImport = { events += "import" }, onIncumbentUse = { events += "use" }).use {
            it.run { _, _ -> }
        }

        assertEquals(listOf("import", "use"), events)
    }

    @Test
    fun `opt in active rows should close a contradiction before any Boolean decision`() {
        val source = SourceProofContext(scope, setOf(real, bool), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "upper" to SourcePremise(SourceInequality(mapOf(real to BigFraction.ONE), BigFraction.MINUS_ONE)),
        ), mapOf(bool to BigFraction.ONE))

        val result = LinearAuthorityInvocation(source, TheoryParams(), activeRows = true).use {
            it.run { _, _ -> }
        }

        val terminal = assertNotNull(result.terminal)
        assertEquals(SourceClaim.Refutation, terminal.claim)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(1L, stages["numericalPartialConflicts"])
        assertEquals(0L, result.stats.openTheory.openBoolDecisions)
        assertNull(stages["numericalChecks"])
        assertNull(result.incumbent)
    }

    @Test
    fun `scoped refutation reuse should skip numerical queries while proving every integer alternative`() {
        val left = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val right = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val half = BigFraction.ofLong(2).reciprocal()
        val sum = mapOf(left to BigFraction.ONE, right to BigFraction.ONE)
        val source = SourceProofContext(scope, setOf(integer, left, right, real), mapOf(
            "left" to SourcePremise(SourceInequality(mapOf(left to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "right" to SourcePremise(SourceInequality(mapOf(right to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "sum-upper" to SourcePremise(SourceInequality(sum, half)),
            "sum-lower" to SourcePremise(SourceInequality(sum.mapValues { it.value.negated() }, half.negated())),
            "positive" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(2),
                real to BigFraction.MINUS_ONE), BigFraction.ONE)),
            "negative" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2),
                real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
        ), mapOf(real to BigFraction.ONE))
        val params = TheoryParams(sourceCuts = false)

        for (recordFeedback in listOf(false, true)) {
            var baselineFeedback = 0
            var reusedFeedback = 0
            val baselineObserver: (SourceNumericalFeedbackResult) -> Unit = { baselineFeedback++ }
            val reusedObserver: (SourceNumericalFeedbackResult) -> Unit = { reusedFeedback++ }

            val baseline = LinearAuthorityInvocation(source, params, boundOrdered = true,
                onNumericalFeedback = baselineObserver.takeIf { recordFeedback }).use { it.run { _, _ -> } }
            val reused = LinearAuthorityInvocation(source, params.copy(sourceRefutationReuse = true,
                sourceRefutationPropagation = recordFeedback),
                boundOrdered = true, onNumericalFeedback = reusedObserver.takeIf { recordFeedback }).use {
                if (!recordFeedback) it.run { _, _ -> } else {
                    var result: LinearInvocationResult? = null
                    repeat(64) { _ ->
                        if (result == null) result = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { _, _ -> }
                    }
                    assertNotNull(result)
                }
            }

            assertEquals(SourceClaim.Refutation, assertNotNull(baseline.terminal).claim)
            val terminal = assertNotNull(reused.terminal)
            assertEquals(SourceClaim.Refutation, terminal.claim)
            assertEquals(SourceEvidenceCheck.Checked,
                SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
            val stages = assertNotNull(reused.stats.smt.completeSearchStages)
            assertTrue((stages["numericalAvoidedQueries"] ?: 0L) +
                (stages["numericalRefutationUnitDeductions"] ?: 0L) > 0L)
            assertTrue(reused.stats.smt.sourceLp.operations < baseline.stats.smt.sourceLp.operations)
            assertEquals(0L, stages["numericalPendingLeaves"])
            if (recordFeedback) assertTrue(reusedFeedback < baselineFeedback)
        }
    }

    @Test
    fun `reused refutations should preserve a checked global optimum`() {
        val left = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val right = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val half = BigFraction.ofLong(2).reciprocal()
        val sum = mapOf(left to BigFraction.ONE, right to BigFraction.ONE)
        val source = SourceProofContext(scope, setOf(integer, left, right, real, bool), mapOf(
            "left" to SourcePremise(SourceInequality(mapOf(left to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "right" to SourcePremise(SourceInequality(mapOf(right to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "sum-upper" to SourcePremise(SourceInequality(sum, half), mapOf(0 to true)),
            "sum-lower" to SourcePremise(SourceInequality(sum.mapValues { it.value.negated() }, half.negated()),
                mapOf(0 to true)),
            "positive" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(2),
                real to BigFraction.MINUS_ONE), BigFraction.ONE)),
            "negative" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2),
                real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
            "feasible" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE),
                BigFraction.ofLong(-2)), mapOf(0 to false)),
        ), mapOf(real to BigFraction.ONE))
        val params = TheoryParams(sourceCuts = false)

        val baseline = LinearAuthorityInvocation(source, params).use { it.run { _, _ -> } }
        val reused = LinearAuthorityInvocation(source, params.copy(sourceRefutationPropagation = true)).use {
            it.run { _, _ -> }
        }

        assertIs<SourceClaim.Optimal>(assertNotNull(baseline.terminal).claim)
        val terminal = assertNotNull(reused.terminal)
        val optimum = assertIs<SourceClaim.Optimal>(terminal.claim)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(2)), optimum.value)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val stages = assertNotNull(reused.stats.smt.completeSearchStages)
        assertTrue(stages.getValue("numericalAvoidedQueries") > 0L)
        assertTrue(stages.getValue("learningSourceRefutationConsumed") > 0L)
        assertTrue(reused.stats.smt.sourceLp.operations < baseline.stats.smt.sourceLp.operations)
        assertEquals(0L, stages["numericalPendingLeaves"])
    }

    @Test
    fun `a unit prefix should avoid a numerical decision while preserving the checked optimum`() {
        val left = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val right = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val height = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val source = SourceProofContext(scope, setOf(integer, left, right, real, height), mapOf(
            "left" to SourcePremise(SourceInequality(mapOf(left to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "right" to SourcePremise(SourceInequality(mapOf(right to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "sum" to SourcePremise(SourceInequality(mapOf(left to BigFraction.MINUS_ONE,
                right to BigFraction.MINUS_ONE), BigFraction.ofLong(2).reciprocal().negated())),
            "left-height" to SourcePremise(SourceInequality(mapOf(left to BigFraction.ONE,
                height to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "right-height" to SourcePremise(SourceInequality(mapOf(right to BigFraction.ONE,
                height to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "positive" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(2),
                real to BigFraction.MINUS_ONE), BigFraction.ONE)),
            "negative" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2),
                real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
        ), mapOf(real to BigFraction.ONE, height to BigFraction.ONE))
        val params = TheoryParams(sourceCuts = false, sourceRefutationReuse = true)

        val cached = LinearAuthorityInvocation(source, params).use { it.run { _, _ -> } }
        val propagated = LinearAuthorityInvocation(source, params.copy(sourceRefutationPropagation = true)).use {
            it.run { _, _ -> }
        }

        assertEquals(SourceValue.Rational(BigFraction.ofLong(2)),
            assertIs<SourceClaim.Optimal>(assertNotNull(cached.terminal).claim).value)
        val terminal = assertNotNull(propagated.terminal)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(2)), assertIs<SourceClaim.Optimal>(terminal.claim).value)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val stages = assertNotNull(propagated.stats.smt.completeSearchStages)
        assertTrue(stages.getValue("numericalRefutationUnitDeductions") > 0L)
        assertTrue(stages.getValue("learningSourceRefutationConsumed") > 0L)
        assertTrue(propagated.stats.smt.sourceLp.operations < cached.stats.smt.sourceLp.operations)
        assertTrue(propagated.stats.openTheory.openTheoryDecisions < cached.stats.openTheory.openTheoryDecisions)
        assertEquals(0L, stages["numericalPendingLeaves"])
    }

    @Test
    fun `retained frontier should consume checked mixed source cuts`() {
        val source = SourceProofContext(scope, setOf(integer, real), mapOf(
            "mixed" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2),
                real to BigFraction.MINUS_ONE), BigFraction.ofLong(-3))),
            "integer" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "real" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ZERO)),
        ), mapOf(integer to BigFraction.ONE, real to BigFraction.ONE))

        val result = LinearAuthorityInvocation(source, TheoryParams(), boundOrdered = true).use {
            it.run { _, _ -> }
        }

        val terminal = assertNotNull(result.terminal)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(2)), assertIs<SourceClaim.Optimal>(terminal.claim).value)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(1L, stages["numericalMaxActiveMixedCuts"])
        assertEquals(1L, stages["numericalCutMixedEligibleRows"])
    }

    @Test
    fun `retained frontier should consume source bound aggregates within the LP operation budget`() {
        val residual = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val source = SourceProofContext(scope, setOf(integer, real, residual), mapOf(
            "row" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(2),
                real to BigFraction.MINUS_ONE, residual to BigFraction.ONE), BigFraction.ofLong(3))),
            "real-lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "real-upper" to SourcePremise(SourceInequality(mapOf(real to BigFraction.ONE), BigFraction.ofLong(2))),
            "residual-lower" to SourcePremise(SourceInequality(mapOf(residual to BigFraction.MINUS_ONE),
                BigFraction.ZERO)),
            "residual-upper" to SourcePremise(SourceInequality(mapOf(residual to BigFraction.ONE),
                BigFraction.ofLong(100))),
        ), mapOf(integer to BigFraction.MINUS_ONE, real to BigFraction.ONE))

        for ((pointCuts, operations) in listOf(false to 1, true to 2)) {
            val result = LinearAuthorityInvocation(source, TheoryParams(sourceAggregateCuts = true,
                sourcePointCuts = pointCuts, sourceLpOperations = operations), boundOrdered = true).use {
                it.run { _, _ -> }
            }

            val terminal = assertNotNull(result.terminal)
            assertEquals(SourceValue.Rational(BigFraction.MINUS_ONE),
                assertIs<SourceClaim.Optimal>(terminal.claim).value)
            assertEquals(SourceEvidenceCheck.Checked,
                SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        }
    }

    @Test
    fun `frontier should consume a sparse residual rejected by small scalar admission`() {
        val reals = (0 until 129).map { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val coefficients = reals.take(65).associateWith { checkNotNull(BigFraction.ofDouble(3.141592653589793)) }
        val value = checkNotNull(BigFraction.ofDouble(0.1))
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "upper" to SourcePremise(SourceInequality(coefficients, value)),
            "lower" to SourcePremise(SourceInequality(coefficients.mapValues { it.value.negated() }, value.negated())),
        ), emptyMap())

        val result = LinearAuthorityInvocation(source, TheoryParams(), boundOrdered = true).use {
            it.run { _, _ -> }
        }

        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(1L, stages["numericalPrimalRecoveryExactAdmissionInputBits"])
        assertEquals(1L, stages["numericalPrimalRecoverySparseCompleted"])
        assertNotNull(result.incumbent)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(assertNotNull(result.terminal)))
    }

    @Test
    fun `borrowing an authority should preserve its exhausted cumulative funding`() {
        val source = SourceProofContext(scope, setOf(real), emptyMap(), mapOf(real to BigFraction.ONE))
        val budget = SourceLpBudget(funding = SourceLpFunding(0, 1000))

        val result = LinearAuthority(budget, retainLp = true).use { authority ->
            LinearAuthorityInvocation(source, TheoryParams(), borrowedAuthority = authority).use {
                it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
            }
        }

        assertEquals(TerminationReason.BudgetExhausted, assertNotNull(result).reason)
        assertEquals(0, budget.operations)
    }

    @Test
    fun `checked source cuts should close a sparse integer contradiction at the root`() {
        val reals = (0 until 128).map { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val source = SourceProofContext(scope, (listOf(integer) + reals).toSet(), mapOf(
            "upper" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(2)), BigFraction.ONE)),
            "lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)),
                BigFraction.MINUS_ONE)),
        ), mapOf(integer to BigFraction.ONE))

        val result = LinearAuthorityInvocation(source, TheoryParams(), boundOrdered = true).use {
            it.run { _, _ -> }
        }

        val terminal = assertNotNull(result.terminal)
        assertEquals(SourceClaim.Refutation, terminal.claim)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(1L, stages["numericalChecks"])
        assertEquals(1L, stages["numericalClosedLeaves"])
        assertEquals(2L, stages["numericalMaxActiveCuts"])
    }

    @Test
    fun `borrowed source cut work should be reported only by the traversal that spent it`() {
        val source = SourceProofContext(scope, setOf(integer), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)),
                BigFraction.MINUS_ONE)),
        ), mapOf(integer to BigFraction.ONE))

        LinearAuthority(SourceLpBudget(maxOperations = 1), retainLp = true).use { authority ->
            val first = LinearAuthorityInvocation(source, TheoryParams(), borrowedAuthority = authority,
                boundOrdered = true).use { it.run { _, _ -> } }
            val second = LinearAuthorityInvocation(source, TheoryParams(), borrowedAuthority = authority,
                boundOrdered = true).use { it.run { _, _ -> } }

            val initial = assertNotNull(first.stats.smt.completeSearchStages)
            val reused = assertNotNull(second.stats.smt.completeSearchStages)
            assertTrue(initial.getValue("numericalCutPreparationWork") > 0L)
            assertEquals(0L, reused["numericalCutPreparationWork"])
            assertEquals(0L, reused["numericalCutVerificationWork"])
        }
    }

    @Test
    fun `borrowing a prepared aggregate family should report no repeated eligibility work`() {
        val source = SourceProofContext(scope, setOf(integer, real), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE,
                real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)),
            "difference" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE,
                real to BigFraction.ONE), BigFraction.ZERO)),
        ), mapOf(integer to BigFraction.ONE))

        LinearAuthority(SourceLpBudget(maxOperations = 1), retainLp = true, aggregateCuts = true).use { authority ->
            val first = LinearAuthorityInvocation(source, TheoryParams(), borrowedAuthority = authority,
                boundOrdered = true).use { it.run { _, _ -> } }
            val second = LinearAuthorityInvocation(source, TheoryParams(), borrowedAuthority = authority,
                boundOrdered = true).use { it.run { _, _ -> } }

            val initial = assertNotNull(first.stats.smt.completeSearchStages)
            val reused = assertNotNull(second.stats.smt.completeSearchStages)
            assertTrue(initial.getValue("numericalCutAggregatePairAttempts") > 0L)
            assertEquals(0L, reused["numericalCutAggregatePairAttempts"])
            assertEquals(0L, reused["numericalCutAggregateCandidates"])
            assertTrue(initial.getValue("numericalMaxRetainedCuts") > 0L)
            assertEquals(initial["numericalMaxRetainedCuts"], reused["numericalMaxRetainedCuts"])
        }
    }

    @Test
    fun `empty cumulative funding should keep an external witness without claiming completion`() {
        val source = SourceProofContext(scope, setOf(real), emptyMap(), mapOf(real to BigFraction.ONE))
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = listOf(BigFraction.ONE))

        val result = LinearAuthorityInvocation(source, TheoryParams(sourceLpWorkLimit = 0),
            external = { sample }).use { it.run { _, _ -> } }

        assertEquals(sample, result.incumbent)
        assertNull(result.terminal)
        assertEquals(TerminationReason.BudgetExhausted, result.reason)
    }

    @Test
    fun `unsliced numerical execution should resume sparse guidance pauses`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val source = SourceProofContext(scope, setOf(real, other), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE,
                other to BigFraction.MINUS_ONE), BigFraction.ofLong(-3))),
            "x" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "y" to SourcePremise(SourceInequality(mapOf(other to BigFraction.MINUS_ONE), BigFraction.ZERO)),
        ), mapOf(real to BigFraction.ONE, other to BigFraction.ofLong(2)))
        val budget = SourceLpBudget(maxOperations = 1)

        val result = LinearAuthority(budget, retainLp = true,
            guidancePolicy = SparseSourceLpPolicy(quantum = 1L)).use { authority ->
            LinearAuthorityInvocation(source, TheoryParams(), borrowedAuthority = authority,
                boundOrdered = true).use { it.run { _, _ -> } }
        }

        val terminal = assertNotNull(result.terminal)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(3)), assertIs<SourceClaim.Optimal>(terminal.claim).value)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        assertTrue(assertNotNull(result.stats.smt.completeSearchStages).getValue("numericalLpPauses") > 0L)
        assertEquals(1, budget.operations)
    }

    @Test
    fun `another grant should resume the same sparse query under one cumulative allowance`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val source = SourceProofContext(scope, setOf(real, other), mapOf(
            "sum" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE,
                other to BigFraction.MINUS_ONE), BigFraction.ofLong(-3))),
            "x" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "y" to SourcePremise(SourceInequality(mapOf(other to BigFraction.MINUS_ONE), BigFraction.ZERO)),
        ), mapOf(real to BigFraction.ONE, other to BigFraction.ofLong(2)))
        val params = TheoryParams(sourceLpWorkLimit = 100_000L, sourceCuts = false)
        fun solve(pauseAfterAdmission: Boolean): LinearInvocationResult {
            val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
            var pause = pauseAfterAdmission
            val budget = SourceLpBudget(maxOperations = 1, funding = funding, onWork = {
                if (pause && it.operations == 1L) {
                    pause = false
                    funding.grant(0L)
                }
            })
            return LinearAuthority(budget, retainLp = true).use { authority ->
                LinearAuthorityInvocation(source, params, borrowedAuthority = authority, boundOrdered = true).use {
                    if (pauseAfterAdmission) {
                        assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> })
                        assertTrue(funding.paused)
                        assertFalse(funding.exhausted)
                        assertEquals(1, budget.operations)
                    }
                    it.run { _, _ -> }
                }
            }.also {
                assertEquals(1, budget.operations)
                assertFalse(funding.exhausted)
            }
        }

        val uninterrupted = solve(false)
        val resumed = solve(true)

        val terminal = assertNotNull(resumed.terminal)
        assertEquals(assertNotNull(uninterrupted.terminal).claim, terminal.claim)
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val uninterruptedStages = assertNotNull(uninterrupted.stats.smt.completeSearchStages)
        val resumedStages = assertNotNull(resumed.stats.smt.completeSearchStages)
        for (key in listOf("numericalFundedWork", "numericalFundedAllocation")) {
            assertEquals(uninterruptedStages.getValue(key), resumedStages.getValue(key))
        }
    }

    @Test
    fun `frontier should close inherited bounds after an incumbent improves without new LP checks`() {
        val source = SourceProofContext(scope, setOf(bool, integer), mapOf(
            "false" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)),
                BigFraction.ofLong(-21)), mapOf(0 to false)),
            "true" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE), mapOf(0 to true)),
        ), mapOf(integer to BigFraction.ONE))

        val result = LinearAuthorityInvocation(source, TheoryParams(maxLeaves = 2), boundOrdered = true,
            cuts = false).use {
            assertNotNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> })
        }

        val terminal = assertNotNull(result.terminal)
        assertEquals(SourceValue.Rational(BigFraction.ONE), assertIs<SourceClaim.Optimal>(terminal.claim).value)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(2L, stages["numericalChecks"])
        assertEquals(2L, stages["numericalInheritedBoundClosures"])
        assertEquals(1L, stages["numericalInheritedCutoffProofReuses"])
    }

    @Test
    fun `sparse frontier should close coordinate conflicts outside exact primal admission`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val reals = (0 until 127).map { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val source = SourceProofContext(scope, (listOf(integer, other) + reals).toSet(), mapOf(
            "first" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)),
                BigFraction.MINUS_ONE)),
            "second" to SourcePremise(SourceInequality(mapOf(other to BigFraction.ofLong(-2)),
                BigFraction.MINUS_ONE)),
        ), mapOf(integer to BigFraction.ONE, other to BigFraction.ONE))

        val result = LinearAuthorityInvocation(source, TheoryParams(), boundOrdered = true, cuts = false).use {
            assertNotNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> })
        }

        val terminal = assertNotNull(result.terminal)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(2)), assertIs<SourceClaim.Optimal>(terminal.claim).value)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(2L, stages["numericalCoordinateConflicts"])
        assertEquals(1L, stages["numericalLpPreparations"])
    }

    @Test
    fun `sparse frontier should combine checked LP refutations over complete integer siblings`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val reals = (0 until 127).map { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val coefficients = mapOf(integer to BigFraction.ofLong(2), other to BigFraction.ofLong(2))
        val source = SourceProofContext(scope, (listOf(integer, other) + reals).toSet(), mapOf(
            "left" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "right" to SourcePremise(SourceInequality(mapOf(other to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "upper" to SourcePremise(SourceInequality(coefficients, BigFraction.ONE)),
            "lower" to SourcePremise(SourceInequality(coefficients.mapValues { it.value.negated() },
                BigFraction.MINUS_ONE)),
        ), mapOf(integer to BigFraction.ONE, other to BigFraction.ONE))

        val result = LinearAuthorityInvocation(source, TheoryParams(), boundOrdered = true, cuts = false).use {
            assertNotNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> })
        }

        val terminal = assertNotNull(result.terminal)
        assertEquals(SourceClaim.Refutation, terminal.claim)
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        val stages = assertNotNull(result.stats.smt.completeSearchStages)
        assertEquals(3L, stages["numericalLpConflicts"])
        assertEquals(3L, stages["numericalClosedLeaves"])
    }

    @Test
    fun `sparse frontier should publish a recovered strict residual point`() {
        val reals = (0 until 129).map { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "positive" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE),
                BigFraction.ZERO, strict = true)),
        ), emptyMap())

        val result = LinearAuthorityInvocation(source, TheoryParams(), boundOrdered = true).use {
            assertNotNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> })
        }

        assertTrue(assertNotNull(assertNotNull(result.incumbent).exactReals).first() > BigFraction.ZERO)
        assertEquals(1L, result.stats.smt.completeSearchStages?.get("numericalPrimalRecoverySourceChecked"))
        assertEquals(SourceEvidenceCheck.Checked,
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(assertNotNull(result.terminal)))
    }

    @Test
    fun `bound frontier should preserve complete sibling proofs across slices`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        for (sense in ObjectiveSense.entries) {
            val direction = if (sense == ObjectiveSense.MINIMIZE) BigFraction.ONE else BigFraction.MINUS_ONE
            val source = SourceProofContext(scope.copy(objective = SourceObjective("sum", sense)),
                setOf(integer, other), mapOf(
                    "first" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2) * direction),
                        BigFraction.MINUS_ONE)),
                    "second" to SourcePremise(SourceInequality(mapOf(other to BigFraction.ofLong(-2) * direction),
                        BigFraction.MINUS_ONE)),
                ), mapOf(integer to BigFraction.ONE, other to BigFraction.ONE))

            LinearAuthorityInvocation(source, TheoryParams(sourceRefutationPropagation = true),
                boundOrdered = true).use { invocation ->
                var result: LinearInvocationResult? = null
                repeat(32) {
                    if (result == null) result = invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE,
                        1) { _, _ -> }
                }

                val terminal = assertNotNull(assertNotNull(result).terminal)
                assertEquals(SourceValue.Rational(BigFraction.ofLong(2) * direction),
                    assertIs<SourceClaim.Optimal>(terminal.claim).value)
                assertEquals(SourceEvidenceCheck.Checked,
                    SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
            }
        }
    }

    @Test
    fun `bound frontier should withhold a global bound for an unchecked Boolean sibling`() {
        val source = SourceProofContext(scope, setOf(bool, real), mapOf(
            "false" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE), mapOf(0 to false)),
            "true" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE),
                BigFraction.ofLong(-10)), mapOf(0 to true)),
        ), mapOf(real to BigFraction.ONE))

        LinearAuthorityInvocation(source, TheoryParams(), boundOrdered = true).use { invocation ->
            invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { _, _ -> }
            invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { _, _ -> }
            val snapshot = invocation.snapshot(TerminationReason.BudgetExhausted)

            assertNotNull(snapshot.incumbent)
            assertNull(snapshot.bound)
            assertNull(snapshot.terminal)
        }
    }

    @Test
    fun `a checked incumbent should close a dominated fractional sibling`() {
        for (sense in ObjectiveSense.entries) {
            val direction = if (sense == ObjectiveSense.MINIMIZE) BigFraction.ONE else BigFraction.MINUS_ONE
            val source = SourceProofContext(
                scope.copy(objective = SourceObjective("x", sense)),
                setOf(bool, integer),
                mapOf(
                    "false" to SourcePremise(
                        SourceInequality(mapOf(integer to direction.negated()), BigFraction.MINUS_ONE),
                        mapOf(0 to false),
                    ),
                    "true" to SourcePremise(
                        SourceInequality(mapOf(integer to BigFraction.ofLong(-2) * direction), BigFraction.ofLong(-3)),
                        mapOf(0 to true),
                    ),
                ),
                mapOf(integer to BigFraction.ONE),
            )

            val result = assertNotNull(LinearAuthorityInvocation(source, TheoryParams(maxLeaves = 2)).use {
                it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
            })

            val terminal = assertNotNull(result.terminal)
            val claim = assertIs<SourceClaim.Optimal>(terminal.claim)
            assertEquals(SourceValue.Rational(direction), claim.value)
            assertEquals(TerminationReason.SearchExhausted, result.reason)
            assertEquals(SourceEvidenceCheck.Checked,
                SourceEvidenceVerifier(source.withLinearAuthority()).verify(terminal))
        }
    }

    @Test
    fun `integer strict positivity should reach an attained integer minimum`() {
        val source = SourceProofContext(
            scope,
            setOf(integer),
            mapOf(
                "positive" to SourcePremise(
                    SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO, strict = true),
                ),
            ),
            mapOf(integer to BigFraction.ONE),
        )

        val result = LinearAuthorityInvocation(source, TheoryParams()).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
        }

        val claim = assertIs<SourceClaim.Optimal>(assertNotNull(result?.terminal).claim)
        assertEquals(SourceValue.Rational(BigFraction.ONE), claim.value)
    }

    @Test
    fun `a source optimum should require both guarded Boolean branches`() {
        val source = SourceProofContext(
            scope,
            setOf(bool, real),
            mapOf(
                "false" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.MINUS_ONE,
                    ),
                    mapOf(0 to false),
                ),
                "true" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.ZERO,
                    ),
                    mapOf(0 to true),
                ),
            ),
            mapOf(real to BigFraction.ONE),
        )

        val result = LinearAuthorityInvocation(source, TheoryParams()).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
        }

        val claim = assertIs<SourceClaim.Optimal>(assertNotNull(result?.terminal).claim)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), claim.value)
    }

    @Test
    fun `incomplete branch coverage should keep the incumbent without a global optimum`() {
        val source = SourceProofContext(
            scope,
            setOf(bool, real),
            mapOf(
                "false" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.MINUS_ONE,
                    ),
                    mapOf(0 to false),
                ),
                "true" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.ZERO,
                    ),
                    mapOf(0 to true),
                ),
            ),
            mapOf(real to BigFraction.ONE),
        )

        val result = LinearAuthorityInvocation(source, TheoryParams(maxLeaves = 1)).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
        }

        assertNull(result?.terminal)
        assertNotNull(result?.incumbent)
        assertNull(result.bound)
    }

    @Test
    fun `an infeasible guarded branch should contribute its checked refutation to global coverage`() {
        val source = SourceProofContext(
            scope,
            setOf(bool, real),
            mapOf(
                "false" to SourcePremise(SourceInequality(emptyMap(), BigFraction.MINUS_ONE), mapOf(0 to false)),
                "true" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.ZERO,
                    ),
                    mapOf(0 to true),
                ),
            ),
            mapOf(real to BigFraction.ONE),
        )

        val result = LinearAuthorityInvocation(source, TheoryParams()).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
        }

        assertIs<SourceClaim.Optimal>(assertNotNull(result?.terminal).claim)
    }

    @Test
    fun `an attained sibling at the global limit should establish attainment`() {
        val source = SourceProofContext(
            scope,
            setOf(bool, real),
            mapOf(
                "false" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.ZERO,
                        strict = true,
                    ),
                    mapOf(0 to false),
                ),
                "true" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.ZERO,
                    ),
                    mapOf(0 to true),
                ),
            ),
            mapOf(real to BigFraction.ONE),
        )

        val result = LinearAuthorityInvocation(source, TheoryParams()).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
        }

        assertIs<SourceClaim.Optimal>(assertNotNull(result?.terminal).claim)
    }

    @Test
    fun `strict branch coverage and one approach should establish a global unattained limit`() {
        val source = SourceProofContext(
            scope,
            setOf(bool, real),
            mapOf(
                "false" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.ZERO,
                        strict = true,
                    ),
                    mapOf(0 to false),
                ),
                "true" to SourcePremise(
                    SourceInequality(
                        mapOf(real to BigFraction.MINUS_ONE),
                        BigFraction.MINUS_ONE,
                    ),
                    mapOf(0 to true),
                ),
            ),
            mapOf(real to BigFraction.ONE),
        )

        val result = LinearAuthorityInvocation(source, TheoryParams()).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
        }

        val claim = assertIs<SourceClaim.Limit>(assertNotNull(result?.terminal).claim)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), claim.value)
    }

    @Test
    fun `a cancelled invocation should preserve an accepted external incumbent`() {
        val source = SourceProofContext(scope, setOf(real), emptyMap(), mapOf(real to BigFraction.ONE))
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = listOf(BigFraction.ONE))
        var stop = false
        val callbacks = ArrayList<Sample>()
        val invocation = LinearAuthorityInvocation(source, TheoryParams(), external = { sample })

        val result = invocation.use {
            it.runSlice(ExecutionControl { stop }, Long.MAX_VALUE, -1) { accepted, _ ->
                callbacks += accepted
                stop = true
            }
        }

        assertNull(result?.terminal)
        assertEquals(sample, result?.incumbent)
        assertEquals(listOf(sample), callbacks)
    }

    @Test
    fun `cancellation after acceptance should keep a checked global bound`() {
        val source = SourceProofContext(
            scope,
            setOf(real),
            mapOf(
                "lower" to SourcePremise(
                    SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE),
                ),
            ),
            mapOf(real to BigFraction.ONE),
        )
        var stop = false
        val invocation = LinearAuthorityInvocation(source, TheoryParams())

        val result = invocation.use {
            it.runSlice(ExecutionControl { stop }, Long.MAX_VALUE, -1) { _, _ -> stop = true }
        }

        assertNull(result?.terminal)
        assertEquals(TerminationReason.Cancelled, result?.reason)
        assertNotNull(result?.incumbent)
        val bound = assertIs<SourceClaim.Bound>(assertNotNull(result.bound).claim)
        assertEquals(SourceValue.Rational(BigFraction.ONE), bound.value)
    }

    @Test
    fun `closing a paused traversal should keep its checked root bound and incumbent`() {
        val source = SourceProofContext(
            scope,
            setOf(integer),
            mapOf(
                "positive" to SourcePremise(
                    SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO, strict = true),
                ),
            ),
            mapOf(integer to BigFraction.ONE),
        )
        val invocation = LinearAuthorityInvocation(source, TheoryParams())

        val paused = invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { _, _ -> }
        invocation.close()
        val snapshot = invocation.snapshot(TerminationReason.Cancelled)

        assertNull(paused)
        assertNull(snapshot.terminal)
        assertNotNull(snapshot.incumbent)
        val bound = assertIs<SourceClaim.Bound>(assertNotNull(snapshot.bound).claim)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), bound.value)
        assertEquals(TerminationReason.Cancelled, snapshot.reason)
    }
}
