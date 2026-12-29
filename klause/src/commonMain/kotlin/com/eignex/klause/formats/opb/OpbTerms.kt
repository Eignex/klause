package com.eignex.klause.formats.opb

import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf

// Keep the common signed-word, single-literal terms in primitive arrays until lowering consumes the row.
internal class OpbTerms(
    private val coefficients: LongArray,
    private val singleLiterals: IntArray,
    private val wideCoefficients: Map<Int, BigInt>?,
    private val products: Map<Int, IntArray>?,
) : AbstractList<OpbTerm>() {
    override val size: Int get() = coefficients.size

    val longCoefficients: LongArray? get() = if (wideCoefficients == null) coefficients else null

    fun coefficient(index: Int): BigInt = wideCoefficients?.get(index) ?: bigIntOf(coefficients[index])

    fun literal(index: Int): Int = singleLiterals[index]

    val hasProducts: Boolean get() = !products.isNullOrEmpty()

    override fun get(index: Int): OpbTerm =
        OpbTerm(coefficient(index), products?.get(index) ?: intArrayOf(literal(index)))
}
