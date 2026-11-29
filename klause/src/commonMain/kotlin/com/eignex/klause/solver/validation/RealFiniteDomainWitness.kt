package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.RationalPolynomialArithmetic
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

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
    cancellation.charge(source.numRealVars.toLong())
    if (cancellation()) return Verification.Indeterminate("finite real membership check cancelled")
    val reals = Array<BigFraction?>(source.numRealVars) { id ->
        sample.exactReals?.get(id) ?: sample.algebraicReals?.get(id)?.rational
            ?: sample.symbolicReals?.get(id)?.rational
    }
    for (factor in source.factors) {
        cancellation.charge(1)
        if (cancellation()) return Verification.Indeterminate("finite real membership check cancelled")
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
            cancellation.charge(1)
            if (cancellation()) return Verification.Indeterminate("finite real membership check cancelled")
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
    if (defining.sparse) {
        return try {
            RationalPolynomialArithmetic(PolynomialArithmetic(cancellation)).evaluate(defining, value).isZero
        } catch (_: PolynomialInterrupted) {
            null
        } catch (_: PolynomialResourceLimit) {
            null
        }
    }
    var residual = BigFraction.ZERO
    for (index in defining.degree downTo 0) {
        cancellation.charge(1)
        if (cancellation()) return null
        residual = residual * value + defining[index]
    }
    return if (cancellation()) null else residual.isZero
}
