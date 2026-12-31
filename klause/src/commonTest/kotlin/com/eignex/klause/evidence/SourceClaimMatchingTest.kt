package com.eignex.klause.evidence

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.RationalInterval
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SourceClaimMatchingTest {
    @Test
    fun `algebraic witness matching should use exact coordinates rather than telemetry`() {
        val roots = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1))
        val first = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), algebraicReals = listOf(roots.last()))
        val equivalent = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1)).last()
        val second = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(100.0), algebraicReals = listOf(equivalent))

        assertEquals(
            SourceEvidenceCheck.Checked,
            matchSourceClaims(
                SourceClaim.Witness(first),
                SourceClaim.Witness(second),
                ExecutionControl.Never,
            ),
        )
    }

    @Test
    fun `equal telemetry should not hide a different exact algebraic witness`() {
        val roots = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1))
        val first = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), algebraicReals = listOf(roots.last()))
        val second = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), algebraicReals = listOf(roots.first()))

        assertIs<SourceEvidenceCheck.Rejected>(
            matchSourceClaims(
                SourceClaim.Witness(first),
                SourceClaim.Witness(second),
                ExecutionControl.Never,
            ),
        )
    }

    @Test
    fun `equivalent rational and algebraic bounds should match exactly`() {
        val value = AlgebraicArithmetic().rational(BigFraction.ONE)
        val first = SourceClaim.Bound(SourceValue.Algebraic(value))
        val second = SourceClaim.Bound(BigFraction.ONE)

        assertEquals(SourceEvidenceCheck.Checked, matchSourceClaims(first, second, ExecutionControl.Never))
    }

    @Test
    fun `missing exact real coordinates should leave claim matching unavailable`() {
        val first = SourceClaim.Witness(Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0)))
        val second = SourceClaim.Witness(Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0)))

        assertIs<SourceEvidenceCheck.Unavailable>(matchSourceClaims(first, second, ExecutionControl.Never))
    }

    @Test
    fun `a different exact objective bound should not reuse captured evidence`() {
        val first = SourceClaim.Bound(BigFraction.ONE)
        val second = SourceClaim.Bound(BigFraction.ofLong(2))

        assertIs<SourceEvidenceCheck.Rejected>(matchSourceClaims(first, second, ExecutionControl.Never))
    }

    @Test
    fun `a rational point algebraic claim without a factory should match its rational value`() {
        val rationalPoint = AlgebraicReal(
            RationalPolynomial.of(-1, 1), 1, RationalInterval(BigFraction.ONE, BigFraction.ONE),
        )

        val check = matchSourceClaims(
            SourceClaim.Bound(SourceValue.Algebraic(rationalPoint)),
            SourceClaim.Bound(BigFraction.ONE),
            ExecutionControl.Never,
        )

        assertEquals(SourceEvidenceCheck.Checked, check)
    }

    @Test
    fun `an unbacked irrational algebraic claim should report unavailable`() {
        val unbackedIrrational = AlgebraicReal(
            RationalPolynomial.of(-2, 0, 1), 2, RationalInterval(BigFraction.ONE, BigFraction.ofLong(2)),
        )

        val check = matchSourceClaims(
            SourceClaim.Bound(SourceValue.Algebraic(unbackedIrrational)),
            SourceClaim.Bound(BigFraction.ONE),
            ExecutionControl.Never,
        )

        assertIs<SourceEvidenceCheck.Unavailable>(check)
    }
}
