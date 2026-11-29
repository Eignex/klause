package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.AbsAffineValue
import com.eignex.klause.factor.arithmetic.AffineAbs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal fun intVariableTerm(variable: Int): IntComb = IntComb.Narrow(LinComb(mapOf(variable to 1L), 0L))

internal fun ProblemBuilder.newIntProductTerm(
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
            terms[result] = WideIntDigits.pow2((i + j) * PRODUCT_DIGIT_WIDTH)
        }
    }
    return IntComb.Wide(WideLinComb(terms, BIG_ZERO))
}

internal fun ProblemBuilder.newWideIntAbs(operand: WideLinComb, upper: BigInt): IntComb {
    val digits = newIntDigits(BIG_ZERO, upper, WideIntDigits.widthFor(BIG_ONE))
    val result = digits.asWideTerm()
    factors += AffineAbs(
        AbsAffineValue(operand.coeffs, operand.constant),
        AbsAffineValue(result.lin.coeffs, result.lin.constant),
    )
    return result
}

private fun ProblemBuilder.productDigits(expression: WideLinComb): IntArray {
    val (lower, upper) = exactLinearBounds(expression, intDomains)
    val digits = newIntDigits(lower, upper, PRODUCT_DIGIT_WIDTH)
    val relation = intCombDiff(digits.asWideTerm(), IntComb.Wide(expression), 0L)
    factors += when (relation) {
        is LinRelation.LongRel -> Linear(relation.coeffs, relation.vars, LinearOp.EQ, relation.bound)
        is LinRelation.WideRel -> Linear(relation.vars, relation.coeffs, LinearOp.EQ, relation.bound)
    }
    return digits.columns
}

// A signed leading digit and nonnegative lower digits give each integer a unique representation.
private fun ProblemBuilder.newIntDigits(lower: BigInt, upper: BigInt, width: Int): WideIntColumns {
    val radix = WideIntDigits.pow2(width)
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

private fun WideIntColumns.asWideTerm(): IntComb.Wide {
    val weights = weights()
    return IntComb.Wide(WideLinComb(columns.indices.associate { columns[it] to weights[it] }, BIG_ZERO))
}

// Even a pair of smallest signed digits has a product within Long.
private const val PRODUCT_DIGIT_WIDTH = 31
