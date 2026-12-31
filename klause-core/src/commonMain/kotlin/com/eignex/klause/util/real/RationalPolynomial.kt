package com.eignex.klause.util.real

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

// Dense storage: univariate polynomials with more coefficient slots use sparse storage instead.
@InternalKlauseApi
const val DENSE_COEFFICIENT_SLOTS: Int = 65_536

@InternalKlauseApi
class RationalPolynomial(coefficients: List<BigFraction>) {
    private val captured = capture(coefficients)
    val coefficients: List<BigFraction> get() = if (captured is SparseCoefficients<*>) captured else captured.toList()
    val degree: Int get() = captured.lastIndex
    val isZero: Boolean get() = captured.isEmpty()
    val sparse: Boolean get() = captured is SparseCoefficients<*>
    operator fun get(degree: Int): BigFraction = captured.getOrElse(degree) { BigFraction.ZERO }

    fun forEachCoefficient(action: (Int, BigFraction) -> Unit) = captured.forEachStored(action)

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is RationalPolynomial || degree != other.degree) return false
        if (!sparse && !other.sparse) return captured == other.captured
        var firstCount = 0
        var secondCount = 0
        var equal = true
        forEachCoefficient { degree, value ->
            if (!value.isZero) firstCount++
            if (value != other[degree]) equal = false
        }
        other.forEachCoefficient { _, value -> if (!value.isZero) secondCount++ }
        return equal && firstCount == secondCount
    }

    override fun hashCode(): Int {
        var hash = 1
        forEachCoefficient { degree, value -> if (!value.isZero) hash = 31 * (31 * hash + degree) + value.hashCode() }
        return hash
    }

    @InternalKlauseApi
    companion object {
        val ZERO = RationalPolynomial(emptyList())
        val ONE = RationalPolynomial(listOf(BigFraction.ONE))
        val X = RationalPolynomial(listOf(BigFraction.ZERO, BigFraction.ONE))
        fun of(vararg coefficients: Long): RationalPolynomial =
            RationalPolynomial(coefficients.map(BigFraction::ofLong))

        @Suppress("UNCHECKED_CAST")
        private fun capture(coefficients: List<BigFraction>): List<BigFraction> {
            val sparse = coefficients as? SparseCoefficients<BigFraction>
            return sparse?.trimTo(sparse.storedDegree + 1) ?: coefficients.dropLastWhile { it.isZero }
        }
    }
}

// The `index`th real root with every nonzero coefficient, by exponent once a dense list would be too long.
internal fun RationalPolynomial.rootString(index: Int): String {
    if (degree < DENSE_COEFFICIENT_SLOTS) return "root($index;[${coefficients.joinToString(",")}])"
    val terms = ArrayList<String>()
    forEachCoefficient { exponent, coefficient -> if (!coefficient.isZero) terms.add("$exponent:$coefficient") }
    return "root($index;{${terms.joinToString(",")}})"
}

@InternalKlauseApi
data class RationalInterval(val lower: BigFraction, val upper: BigFraction) {
    init {
        require(lower <= upper)
    }
    val isPoint: Boolean get() = lower == upper
}
