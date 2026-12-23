package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.isConstant
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.productBounds
import com.eignex.klause.lowering.scaleByConst
import com.eignex.klause.lowering.toWide
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal fun Compiler.Builder.integerProduct(parts: List<IntComb>): IntComb {
    var result: IntComb = IntComb.Narrow(LinComb(emptyMap(), 1L))
    for (part in parts) {
        sourceCancellation.polynomialSourceCheckpoint(1)
        result = if (result.isConstant()) scaleByConst(part, result)
        else if (part.isConstant()) scaleByConst(result, part)
        else {
            if (inferringBounds) smtUnsupported("nonlinear product requires source lowering")
            val left = (result as? IntComb.Narrow)?.lin ?: smtUnsupported("wide nonlinear product")
            val right = (part as? IntComb.Narrow)?.lin ?: smtUnsupported("wide nonlinear product")
            val a = productRange(left)
            val b = productRange(right)
            val bounds = if (a == null || b == null) null else {
                productBounds(a.first, a.last, b.first, b.last)?.takeUnless { it.first == Long.MIN_VALUE }
                    ?: smtUnsupported("nonlinear product exceeds signed word range")
            }
            val value = newInt(bounds?.first, bounds?.last)
            factors.add(Product(productIntColumn(left, a), productIntColumn(right, b), value))
            IntComb.Narrow(LinComb(mapOf(value to 1L), 0))
        }
    }
    return result
}

internal fun Compiler.Builder.productRange(term: LinComb): LongRange? {
    if (term.constant == Long.MIN_VALUE || term.coeffs.values.any { it == Long.MIN_VALUE }) {
        smtUnsupported("nonlinear product requires representable operands")
    }
    val (lo, hi) = wideRange(term.toWide()) ?: return null
    if (!lo.fitsLong() || !hi.fitsLong() || lo == bigIntOf(Long.MIN_VALUE)) {
        smtUnsupported("nonlinear product requires representable operands")
    }
    return lo.toLongExact()..hi.toLongExact()
}

internal fun Compiler.Builder.productIntColumn(term: LinComb, bounds: LongRange?): Int {
    term.asSimpleVar()?.let { return it }
    val value = newInt(bounds?.first, bounds?.last)
    postLinearRel(LinComb(mapOf(value to 1L), 0), term, LinearOp.EQ)
    return value
}

internal fun Compiler.Builder.realProduct(parts: List<RealComb>): Res.R {
    var result = RealComb(emptyMap(), emptyMap(), BigFraction.ONE)
    for (part in parts) {
        sourceCancellation.polynomialSourceCheckpoint(1)
        result = when {
            result.isConstant -> part.scaled(result.constant)
            part.isConstant -> result.scaled(part.constant)
            else -> {
                if (inferringBounds) smtUnsupported("nonlinear product requires source lowering")
                val leftInt = result.toLinCombOrNull()
                val rightInt = part.toLinCombOrNull()
                if (leftInt != null && rightInt != null) {
                    when (val product = integerProduct(listOf(IntComb.Narrow(leftInt), IntComb.Narrow(rightInt)))) {
                        is IntComb.Narrow -> product.lin.toRealComb()
                        is IntComb.Wide -> product.lin.toRealComb()
                    }
                } else {
                    val value = nextReal++
                    val left = if (leftInt != null) mixedProductIntColumn(leftInt) else productRealColumn(result)
                    val right = if (rightInt != null) mixedProductIntColumn(rightInt) else productRealColumn(part)
                    factors.add(
                        if (leftInt != null) {
                            Product.mixed(left, right, value)
                        } else if (rightInt != null) {
                            Product.mixed(right, left, value)
                        } else Product.real(left, right, value),
                    )
                    RealComb(emptyMap(), mapOf(value to BigFraction.ONE), BigFraction.ZERO)
                }
            }
        }
    }
    return Res.R(result)
}

private fun Compiler.Builder.mixedProductIntColumn(term: LinComb): Int {
    val bounds = productRange(term)
    if (bounds != null && (bounds.first < -MAX_EXACT_INTEGER || bounds.last > MAX_EXACT_INTEGER)) {
        smtUnsupported("mixed product integer operand exceeds exact floating coefficient range")
    }
    return productIntColumn(term, bounds)
}

internal fun Compiler.Builder.productRealColumn(term: RealComb): Int {
    if (term.intCoeffs.isEmpty() && term.constant.isZero && term.realCoeffs.size == 1) {
        val (id, coefficient) = term.realCoeffs.entries.single()
        if (coefficient == BigFraction.ONE) return id
    }
    val value = nextReal++
    val column = RealComb(emptyMap(), mapOf(value to BigFraction.ONE), BigFraction.ZERO)
    factors.add(Clause(intArrayOf(reifyRealRel("=", column, term))))
    return value
}
