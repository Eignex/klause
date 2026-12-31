package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

@InternalKlauseApi
fun intVariableTerm(variable: Int): IntComb = IntComb.Narrow(LinComb(mapOf(variable to 1L), 0L))

@InternalKlauseApi
fun ProblemBuilder.newIntProductTerm(
    left: IntComb,
    right: IntComb,
    materialize: (IntComb, IntDomain) -> Int,
): IntComb {
    val leftDomain = linearDomain(left, intDomains)
    val rightDomain = linearDomain(right, intDomains)
    if (leftDomain != null && rightDomain != null) {
        val product = productBounds(leftDomain, rightDomain)
        if (product != null) {
            return intVariableTerm(
                newIntProduct(materialize(left, leftDomain), materialize(right, rightDomain), product),
            )
        }
    }
    val leftAffine = left.toWide()
    val rightAffine = right.toWide()
    val a = productDigits(leftAffine)
    val b = if (leftAffine == rightAffine) a else productDigits(rightAffine)
    val terms = HashMap<Int, BigInt>()
    for (i in a.indices) {
        for (j in b.indices) {
            val x = a[i]
            val y = b[j]
            val domain = checkNotNull(productBounds(intDomains[x], intDomains[y]))
            val result = newIntProduct(x, y, domain)
            terms[result] = BIG_ONE.shl((i + j) * PRODUCT_DIGIT_WIDTH)
        }
    }
    return IntComb.Wide(WideLinComb(terms, BIG_ZERO))
}

@InternalKlauseApi
fun ProblemBuilder.newWideIntAbs(operand: WideLinComb, upper: BigInt): IntComb {
    val digits = newIntDigits(BIG_ZERO, upper, MAX_DIGIT_WIDTH)
    val result = digits.asWideTerm()
    factors += Abs(
        WideAffineInt(operand.coeffs, operand.constant),
        WideAffineInt(result.lin.coeffs, result.lin.constant),
    )
    return result
}

private fun ProblemBuilder.productDigits(expression: WideLinComb): IntArray {
    val (lower, upper) = exactLinearBounds(expression, intDomains)
    val digits = newIntDigits(lower, upper, PRODUCT_DIGIT_WIDTH)
    factors += intRelation(digits.asWideTerm(), IntComb.Wide(expression), LinearOp.EQ).factor()
    return digits.columns
}

// A signed leading digit and nonnegative lower digits give each integer a unique representation.
private fun ProblemBuilder.newIntDigits(lower: BigInt, upper: BigInt, width: Int): WideIntColumns {
    val radix = BIG_ONE.shl(width)
    val digitMax = (radix - BIG_ONE).toLongExact()
    var lo = lower
    var hi = upper
    val digits = IntArrayList()
    while (lo < -radix || hi >= radix) {
        digits.add(newInt(IntDomain(0L, digitMax)))
        lo = floorDiv(lo, radix)
        hi = floorDiv(hi, radix)
    }
    digits.add(newInt(IntDomain(lo.toLongExact(), hi.toLongExact())))
    return WideIntColumns(digits.toIntArray(), width)
}

private class WideIntColumns(val columns: IntArray, private val width: Int) {
    fun asWideTerm(): IntComb.Wide {
        val terms = columns.indices.associate { columns[it] to BIG_ONE.shl(width * it) }
        return IntComb.Wide(WideLinComb(terms, BIG_ZERO))
    }
}

// The widest digit whose radix fits a signed Long.
private const val MAX_DIGIT_WIDTH = 62

// Even a pair of smallest signed digits has a product within Long.
private const val PRODUCT_DIGIT_WIDTH = 31
