package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.real.SparseCoefficients

internal class AlgebraicPolynomial private constructor(
    private val captured: List<AlgebraicReal>?,
    val specialization: AlgebraicSpecialization?,
) {
    constructor(coefficients: List<AlgebraicReal>) : this(
        if (coefficients is SparseCoefficients<*>) coefficients else coefficients.toList(), null,
    )
    constructor(specialization: AlgebraicSpecialization) : this(null, specialization)

    val degree: Int get() = captured?.lastIndex ?: checkNotNull(specialization).degree
    val isZero: Boolean get() = degree < 0

    fun coefficients(arithmetic: AlgebraicArithmetic): List<AlgebraicReal> {
        arithmetic.arithmetic.step()
        captured?.let { return if (it is SparseCoefficients<*>) it else it.toList() }
        val source = checkNotNull(specialization)
        return source.coefficients.map { arithmetic.evaluate(it, source.base) }
    }
}
