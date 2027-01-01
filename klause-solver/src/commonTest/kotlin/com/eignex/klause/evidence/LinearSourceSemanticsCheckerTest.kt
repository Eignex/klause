package com.eignex.klause.evidence

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.RationalInterval
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class LinearSourceSemanticsCheckerTest {
    private val x = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
    private val scope = SourceScope(
        SourceRevision("source-hash", "exact-affine-v1"),
        objective = SourceObjective("objective-hash", ObjectiveSense.MINIMIZE),
    )
    private val lower = premise(-1L, x to -1L)
    private val checker = LinearSourceSemanticsChecker(setOf(x), listOf(lower))

    @Test
    fun `integer indicator rows should constrain exactly the enabled original points`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        for (trigger in listOf(0L, 1L)) {
            val row = SourcePremise(lower.inequality, emptyMap(), mapOf(integer to BigFraction.ofLong(trigger)))
            val checker = LinearSourceSemanticsChecker(setOf(x, integer), listOf(row))
            val enabled = Sample(
                booleanArrayOf(),
                longArrayOf(trigger),
                doubleArrayOf(0.0),
                exactReals = listOf(BigFraction.ZERO),
            )
            val disabled = Sample(
                booleanArrayOf(),
                longArrayOf(1L - trigger),
                doubleArrayOf(0.0),
                exactReals = listOf(BigFraction.ZERO),
            )

            assertIs<SourceEvidenceCheck.Rejected>(checker.witness(enabled, scope, ExecutionControl.Never))
            assertEquals(SourceEvidenceCheck.Checked, checker.witness(disabled, scope, ExecutionControl.Never))
        }
    }

    @Test
    fun `an exact rational point should satisfy original source rows`() {
        val value = BigFraction.of(bigIntOf(3), bigIntOf(2))
        val sample = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(value.toDouble()),
            exactReals = listOf(value),
        )

        assertEquals(SourceEvidenceCheck.Checked, checker.witness(sample, scope, ExecutionControl.Never))
    }

    @Test
    fun `an algebraic point should be checked without rounded coordinate authority`() {
        val value = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1)).last()
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), algebraicReals = listOf(value))

        assertEquals(SourceEvidenceCheck.Checked, checker.witness(sample, scope, ExecutionControl.Never))
    }

    @Test
    fun `a source point should satisfy the actual invocation restrictions`() {
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = listOf(BigFraction.ONE))
        val conditioned = scope.copy(condition = SourceCondition(lower = mapOf(x to BigFraction.ofLong(2))))

        assertIs<SourceEvidenceCheck.Rejected>(checker.witness(sample, conditioned, ExecutionControl.Never))
    }

    @Test
    fun `strict source rows should reject their boundary`() {
        val row = premise(-1L, x to -1L, strict = true)
        val checker = LinearSourceSemanticsChecker(setOf(x), listOf(row))
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), exactReals = listOf(BigFraction.ONE))

        assertIs<SourceEvidenceCheck.Rejected>(checker.witness(sample, scope, ExecutionControl.Never))
    }

    @Test
    fun `an unbacked irrational point should report unavailable`() {
        val unbacked = AlgebraicReal(
            RationalPolynomial.of(-2, 0, 1), 2, RationalInterval(BigFraction.ONE, BigFraction.ofLong(2)),
        )
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), algebraicReals = listOf(unbacked))

        assertIs<SourceEvidenceCheck.Unavailable>(checker.witness(sample, scope, ExecutionControl.Never))
    }
}
