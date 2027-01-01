package com.eignex.klause.solver.validation

import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.SparseCoefficients
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.powerBySquaring

internal fun checkRealFiniteDomains(
    source: Problem,
    sample: Sample,
    cancellation: ExecutionControl,
): Verification<List<BigFraction>, Unit> = if (sample.numRealVars != source.numRealVars) {
    Verification.Rejected("assignment does not cover the real variables")
} else {
    finiteDomainCoordinates(source, sample, cancellation)
}

private fun finiteDomainCoordinates(
    source: Problem,
    sample: Sample,
    cancellation: ExecutionControl,
): Verification<List<BigFraction>, Unit> {
    if (cancellation.stoppedAfter(source.numRealVars.toLong())) {
        return Verification.Indeterminate("finite real membership check cancelled")
    }
    val reals = Array<BigFraction?>(source.numRealVars) { id ->
        sample.exactReals?.get(id) ?: sample.algebraicReals?.get(id)?.rational
            ?: sample.symbolicReals?.get(id)?.rational
    }
    for (factor in source.factors) {
        if (cancellation.stoppedAfter()) return Verification.Indeterminate("finite real membership check cancelled")
        if (factor !is RealFiniteDomain) continue
        if (factor.size == 0) return Verification.Rejected("real ${factor.variable} has an empty declared value set")
        val id = factor.variable
        val exact = sample.exactReals?.get(id)
        val algebraic = sample.algebraicReals?.get(id) ?: sample.symbolicReals?.get(id)?.algebraic
        if (exact == null && algebraic == null) {
            return Verification.Indeterminate("finite real membership has no comparable exact coordinate")
        }
        var member: BigFraction? = null
        for (index in 0 until factor.size) {
            if (cancellation.stoppedAfter()) return Verification.Indeterminate("finite real membership check cancelled")
            val value = requireNotNull(BigFraction.ofDouble(factor.valueAt(index)))
            val matches = if (exact != null) exact == value else {
                val root = requireNotNull(algebraic)
                root.rational?.let { it == value } ?: isolatedRationalRoot(root, value, cancellation)
                    ?: return Verification.Indeterminate("finite real membership check cancelled")
            }
            if (matches) {
                member = value
                break
            }
        }
        if (cancellation()) return Verification.Indeterminate("finite real membership check cancelled")
        if (member == null) return Verification.Rejected("real ${factor.variable} is outside its declared values")
        reals[id] = member
    }
    if (cancellation()) return Verification.Indeterminate("finite real membership check cancelled")
    if (reals.any { it == null }) return Verification.Indeterminate("continuous values are not rationally certified")
    return Verification.Accepted(Candidate(reals.map { requireNotNull(it) }, Unit))
}

private fun isolatedRationalRoot(
    root: AlgebraicReal,
    value: BigFraction,
    cancellation: ExecutionControl,
): Boolean? {
    if (cancellation()) return null
    if (value <= root.lowerBound || value >= root.upperBound) return false
    val defining = root.definingPolynomial
    val coefficients = defining.coefficients
    if (coefficients is SparseCoefficients<*>) {
        @Suppress("UNCHECKED_CAST")
        return evaluateSparseZero(coefficients as SparseCoefficients<BigFraction>, value, cancellation)
    }
    var residual = BigFraction.ZERO
    for (index in defining.degree downTo 0) {
        if (cancellation.stoppedAfter()) return null
        residual = residual * value + defining[index]
    }
    return if (cancellation()) null else residual.isZero
}

private fun evaluateSparseZero(
    coefficients: SparseCoefficients<BigFraction>,
    at: BigFraction,
    cancellation: ExecutionControl,
): Boolean? {
    if (coefficients.storedCount == 0) return true
    if (at.isZero) return coefficients[0].isZero
    fun power(exponent: Int): BigFraction? {
        if (exponent == 0) return BigFraction.ONE
        val minimumBits = at.maxBitLength() - 1L
        if (minimumBits > (Int.MAX_VALUE - 1L) / exponent) return null
        val resultBits = minimumBits * exponent + 1L
        if (resultBits > SPARSE_ROOT_CHECKPOINT_BITS && cancellation.stoppedAfter(resultBits / Long.SIZE_BITS)) {
            return null
        }
        return powerBySquaring(at, BigFraction.ONE, exponent, step = {
            if (cancellation.stoppedAfter()) return null
        }) { left, right ->
            if (cancellation.stoppedAfter()) return null
            left * right
        }
    }
    var degree = coefficients.lastIndex
    var value = coefficients[degree]
    for (position in coefficients.storedCount - 2 downTo 0) {
        val next = coefficients.degreeAt(position)
        val scaled = if (value.isZero) value else value * (power(degree - next) ?: return null)
        if (cancellation.stoppedAfter()) return null
        value = scaled + coefficients[next]
        degree = next
    }
    val result = if (value.isZero) value else value * (power(degree) ?: return null)
    return if (cancellation()) null else result.isZero
}

// Charge work before allocating a sparse power whose result spans more than this many bits.
private const val SPARSE_ROOT_CHECKPOINT_BITS = 1024L
