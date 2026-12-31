package com.eignex.klause.lp.optimization

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceInequality
import com.eignex.klause.evidence.SourcePremise
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.SourceSemanticsChecker
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.evidence.premise
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearAuthorityGuidanceTest : LinearAuthoritySources() {
    @Test
    fun `paused source guidance should retain one admitted operation across slices`() {
        val source = summedSource
        val budget = SourceLpBudget(maxOperations = 1)

        LinearAuthority(budget, retainLp = true, guidancePolicy = SparseSourceLpPolicy(quantum = 1L)).use { authority ->
            var result = authority.advance(source, ExecutionControl.Never)
            assertTrue(result.paused)
            assertNull(result.bound)
            assertTrue(result.relaxedPoint.isEmpty())
            repeat(32) {
                if (result.paused) result = authority.advance(source, ExecutionControl.Never)
            }

            val terminal = assertNotNull(result.evidence)
            assertEquals(SourceValue.Rational(BigFraction.ofLong(3)),
                assertIs<SourceClaim.Optimal>(terminal.claim).value)
            source.assertAccepts(terminal)
            val floatWork = budget.measuredFloatWork
            val certificateWork = budget.measuredBoundCertificationWork
            authority.advance(source, ExecutionControl.Never)
            assertEquals(floatWork, budget.measuredFloatWork)
            assertEquals(certificateWork, budget.measuredBoundCertificationWork)
        }
    }

    @Test
    fun `sparse guidance should reconstruct fixed source values beyond floating precision`() {
        val value = BigFraction.ofLong(9007199254740993L)
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), value.negated())),
            "upper" to SourcePremise(SourceInequality(mapOf(real to BigFraction.ONE), value)),
        ), mapOf(real to BigFraction.ONE))

        LinearAuthority(SourceLpBudget(maxOperations = 1), retainLp = true).use { authority ->
            val result = authority.advance(source, ExecutionControl.Never)

            val terminal = assertNotNull(result.evidence)
            assertEquals(SourceValue.Rational(value), assertIs<SourceClaim.Optimal>(terminal.claim).value)
            assertEquals(value, assertNotNull(result.incumbent?.exactReals).first())
            source.assertAccepts(terminal)
        }
    }

    @Test
    fun `sparse guidance should recover a strict real residual without changing a wide integer`() {
        val coordinates = (0 until 128).map { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val value = BigFraction.ofLong(9007199254740993L)
        val source = SourceProofContext(scope, (coordinates + integer).toSet(), mapOf(
            "positive" to premise(0L, real to -1L, strict = true),
            "integerLower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE),
                value.negated())),
            "integerUpper" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ONE), value)),
        ), emptyMap())
        val budget = SourceLpBudget(maxOperations = 2)

        LinearAuthority(budget, retainLp = true).use { authority ->
            val result = authority.advance(source, ExecutionControl.Never)

            val sample = assertNotNull(result.incumbent)
            assertEquals(value.num, sample.exactIntValue(0))
            assertTrue(assertNotNull(sample.exactReals).first() > BigFraction.ZERO)
            source.assertAccepts(assertNotNull(result.evidence))
            val operations = budget.operations
            val repeated = authority.advance(source, ExecutionControl.Never)
            assertNotNull(repeated.incumbent)
            assertEquals(operations, budget.operations)
        }
    }

    @Test
    fun `sparse recovery should decline when its shared source operations are exhausted`() {
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "positive" to premise(0L, real to -1L, strict = true),
        ), emptyMap())

        for ((operations, recovered) in listOf(1 to false, 2 to true)) {
            val result = LinearAuthority(SourceLpBudget(maxOperations = operations), retainLp = true).use {
                it.advance(source, ExecutionControl.Never)
            }

            assertEquals(recovered, result.incumbent != null)
            assertEquals(recovered, result.evidence != null)
        }
    }

    @Test
    fun `funding paused recovery should resume without caching a missing point`() {
        val value = checkNotNull(BigFraction.ofDouble(0.1))
        val coefficients = mapOf(real to BigFraction.ofLong(3), other to BigFraction.ofLong(3))
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "upper" to SourcePremise(SourceInequality(coefficients, value)),
            "lower" to SourcePremise(SourceInequality(coefficients.mapValues { it.value.negated() }, value.negated())),
        ), emptyMap())
        val funding = SourceLpFunding(1_000_000_000L, Long.MAX_VALUE)
        var pauseGuide = true
        val budget = SourceLpBudget(maxOperations = 2, funding = funding, onWork = { work ->
            if (pauseGuide && work.floatWork > 0L) {
                pauseGuide = false
                funding.charge(100_000_000L)
            }
        })
        funding.grant(100_000_000L)

        LinearAuthority(budget, retainLp = true).use { authority ->
            val paused = authority.advance(source, ExecutionControl.Never)
            assertTrue(paused.paused)
            assertNull(paused.incumbent)
            funding.grant(100_000_000L)
            val resumed = authority.advance(source, ExecutionControl.Never)

            assertNotNull(resumed.incumbent)
            source.assertAccepts(assertNotNull(resumed.evidence))
        }
    }

    @Test
    fun `a recovered nominal point should still require the original source checker`() {
        var checked = false
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "positive" to premise(0L, real to -1L, strict = true),
        ), emptyMap(), semanticsChecker = object : SourceSemanticsChecker {
            override fun witness(
                sample: Sample, scope: SourceScope, cancellation: ExecutionControl,
            ): SourceEvidenceCheck {
                checked = true
                return SourceEvidenceCheck.Rejected("source restriction")
            }

            override fun ray(
                claim: SourceClaim.Ray, scope: SourceScope, cancellation: ExecutionControl,
            ): SourceEvidenceCheck = SourceEvidenceCheck.Unavailable("no source ray")
        })

        val result = LinearAuthority(SourceLpBudget(), retainLp = true).use {
            it.advance(source, ExecutionControl.Never)
        }

        assertTrue(checked)
        assertNull(result.incumbent)
        assertNull(result.evidence)
    }

    @Test
    fun `a fractional relaxation should still recover an integer incumbent`() {
        val source = SourceProofContext(scope, setOf(integer), mapOf(
            "lower" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.ofLong(-2)), BigFraction.MINUS_ONE)),
        ), mapOf(integer to BigFraction.ONE))
        val funding = SourceLpFunding(1_000_000L, 4_000_000L).apply { grant(1_000_000L) }

        val result = LinearAuthority(SourceLpBudget(funding = funding), retainLp = true).use {
            it.advance(source, ExecutionControl.Never, cuts = true)
        }

        assertEquals(1L, assertNotNull(result.incumbent).intValue(0))
    }

    @Test
    fun `wide strict recovery should preserve the gap between a feasible point and its bound`() {
        val source = SourceProofContext(scope, reals.toSet(), mapOf(
            "positive" to premise(0L, real to -1L, strict = true),
        ), mapOf(real to BigFraction.ONE))

        val result = LinearAuthority(SourceLpBudget(), retainLp = true).use {
            it.advance(source, ExecutionControl.Never)
        }

        assertTrue(assertNotNull(assertNotNull(result.incumbent).exactReals).first() > BigFraction.ZERO)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), assertIs<SourceClaim.Bound>(
            assertNotNull(result.bound).claim).value)
        val terminal = assertNotNull(result.evidence)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), assertIs<SourceClaim.Limit>(terminal.claim).value)
        source.assertAccepts(terminal)
    }

    @Test
    fun `changed source conditions should discard a suspended guidance cursor`() {
        val source = summedSource
        val changed = source.atScope(scope.copy(condition = SourceCondition(
            lower = mapOf(real to BigFraction.ofLong(4)))))
        val budget = SourceLpBudget(maxOperations = 2)

        LinearAuthority(budget, retainLp = true, guidancePolicy = SparseSourceLpPolicy(quantum = 1L)).use { authority ->
            assertTrue(authority.advance(source, ExecutionControl.Never).paused)
            var result = authority.advance(changed, ExecutionControl.Never)
            repeat(32) {
                if (result.paused) result = authority.advance(changed, ExecutionControl.Never)
            }

            val terminal = assertNotNull(result.evidence)
            assertEquals(SourceValue.Rational(BigFraction.ofLong(4)),
                assertIs<SourceClaim.Optimal>(terminal.claim).value)
            changed.assertAccepts(terminal)
        }
    }

    @Test
    fun `fractional proposals should retain every eligible coordinate and floor negative values`() {
        val other = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val half = BigFraction.of(bigIntOf(1), bigIntOf(2))
        val source = SourceProofContext(scope, setOf(integer, other), mapOf(
            "first" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), half)),
            "second" to SourcePremise(SourceInequality(mapOf(other to BigFraction.MINUS_ONE), half.negated())),
        ), mapOf(integer to BigFraction.ONE, other to BigFraction.ONE))

        val result = LinearAuthority(SourceLpBudget()).check(source, ExecutionControl.Never)

        assertEquals(listOf(integer to half.negated(), other to half), result.fractional)
        assertEquals(integer to BigFraction.MINUS_ONE, result.split)
        assertNull(result.evidence)
    }
}
