package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.integerPowerOrNull
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

@InternalKlauseApi
inline fun ProblemBuilder.newIntExpression(
    expression: IntComb,
    domain: IntDomain,
    define: (Int, LongArray, IntArray, Long) -> Unit = { _, _, _, _ -> },
): Int {
    val result = newInt(domain)
    val narrow = expression as? IntComb.Narrow
    if (narrow == null || Long.MIN_VALUE in narrow.coeffs.values) {
        val wide = expression.toWide()
        val operands = wide.coeffs.keys.toIntArray()
        val coefficients = Array(operands.size + 1) {
            if (it < operands.size) -wide.coeffs.getValue(operands[it]) else BIG_ONE
        }
        factors += Linear(operands + result, coefficients, LinearOp.EQ, wide.constant)
    } else {
        val operands = narrow.coeffs.keys.toIntArray()
        val coefficients = LongArray(operands.size + 1) {
            if (it < operands.size) -narrow.coeffs.getValue(operands[it]) else 1L
        }
        val variables = operands + result
        factors += Linear(coefficients, variables, LinearOp.EQ, narrow.constant)
        define(result, coefficients, variables, narrow.constant)
    }
    return result
}

@InternalKlauseApi
fun ProblemBuilder.newBooleanInt(literal: Int): Int {
    val result = newInt(0L, 1L)
    channelBoolTo01(factors, Lit.variable(literal), result, whenTrue = Lit.isPositive(literal))
    return result
}

// An ordinary use must promote a channel first emitted for an implied constraint.
@InternalKlauseApi
fun ProblemBuilder.sharedBooleanInt(
    literal: Int,
    columns: MutableIntIntMap,
    implied: ImpliedFactors,
    classified: Boolean,
): Int {
    val start = factors.size
    val existing = columns.getOrDefault(literal, -1)
    val column = if (existing >= 0) existing else newBooleanInt(literal).also { columns.put(literal, it) }
    implied.define(column, start, factors.size, classified)
    return column
}

@InternalKlauseApi
fun ProblemBuilder.newIntSelection(
    index: Int,
    entries: LongArray,
    domain: IntDomain,
): Int {
    val result = newInt(domain)
    factors += Element(index, result, entries, arrIsVars = true, indexOffset = 0)
    return result
}

@InternalKlauseApi
fun ProblemBuilder.newIntExtreme(
    entries: IntArray,
    max: Boolean,
    domain: IntDomain,
): Int {
    val result = newInt(domain)
    factors += ArrayMinMax(result, entries, max)
    return result
}

@InternalKlauseApi
fun ProblemBuilder.intAbs(operand: Int, result: Int) {
    factors += Abs(operand, result)
}

@InternalKlauseApi
fun ProblemBuilder.newIntProduct(
    left: Int,
    right: Int,
    domain: IntDomain,
): Int {
    val result = newInt(domain)
    factors += Product(left, right, result)
    return result
}

@InternalKlauseApi
fun selectionBounds(entries: IntArray, domains: List<IntDomain>): IntDomain =
    IntDomain(entries.minOf { domains[it].min }, entries.maxOf { domains[it].max })

@InternalKlauseApi
fun extremeBounds(entries: IntArray, domains: List<IntDomain>, max: Boolean): IntDomain = if (max) {
    IntDomain(entries.maxOf { domains[it].min }, entries.maxOf { domains[it].max })
} else {
    IntDomain(entries.minOf { domains[it].min }, entries.minOf { domains[it].max })
}

@InternalKlauseApi
fun absBounds(domain: IntDomain): IntDomain? {
    if (domain.min == Long.MIN_VALUE) return null
    val lower = when {
        domain.min <= 0L && domain.max >= 0L -> 0L
        domain.min > 0L -> domain.min
        else -> -domain.max
    }
    return IntDomain(lower, maxOf(kotlin.math.abs(domain.min), kotlin.math.abs(domain.max)))
}

@InternalKlauseApi
fun linearDomain(expression: IntComb, domains: List<IntDomain>): IntDomain? {
    if (expression is IntComb.Narrow) {
        expression.asSimpleVar()?.let { return domains[it] }
        narrowLinearDomain(expression, domains)?.let { return it }
    }
    val (lower, upper) = exactLinearBounds(expression.toWide(), domains)
    return if (lower.fitsLong() && upper.fitsLong()) IntDomain(lower.toLongExact(), upper.toLongExact()) else null
}

private fun narrowLinearDomain(expression: IntComb.Narrow, domains: List<IntDomain>): IntDomain? {
    var lower = expression.constant
    var upper = expression.constant
    for ((variable, coefficient) in expression.coeffs) {
        val domain = domains[variable]
        val first = mulExactOrNull(coefficient, domain.min) ?: return null
        val last = mulExactOrNull(coefficient, domain.max) ?: return null
        lower = addExactOrNull(lower, minOf(first, last)) ?: return null
        upper = addExactOrNull(upper, maxOf(first, last)) ?: return null
    }
    return IntDomain(lower, upper)
}

@InternalKlauseApi
fun exactLinearBounds(expression: IntComb.Wide, domains: List<IntDomain>): Pair<BigInt, BigInt> {
    var lower = expression.constant
    var upper = expression.constant
    for ((variable, coefficient) in expression.coeffs) {
        val domain = domains[variable]
        val first = coefficient * bigIntOf(domain.min)
        val last = coefficient * bigIntOf(domain.max)
        lower += minOf(first, last)
        upper += maxOf(first, last)
    }
    return lower to upper
}

@InternalKlauseApi
fun powerBounds(lo: Long, hi: Long, exponent: Int): LongRange? {
    val first = integerPowerOrNull(lo, exponent) ?: return null
    val last = integerPowerOrNull(hi, exponent) ?: return null
    val includesMinimum = exponent > 0 && exponent and 1 == 0 && lo <= 0L && hi >= 0L
    val lower = if (includesMinimum) 0L else minOf(first, last)
    return lower..maxOf(first, last)
}

@InternalKlauseApi
fun productBounds(left: IntDomain, right: IntDomain): IntDomain? =
    productBounds(left.min, left.max, right.min, right.max)?.let { IntDomain(it.first, it.last) }

@InternalKlauseApi
fun productBounds(leftLo: Long, leftHi: Long, rightLo: Long, rightHi: Long): LongRange? {
    val ll = mulExactOrNull(leftLo, rightLo) ?: return null
    val lu = mulExactOrNull(leftLo, rightHi) ?: return null
    val ul = mulExactOrNull(leftHi, rightLo) ?: return null
    val uu = mulExactOrNull(leftHi, rightHi) ?: return null
    return minOf(minOf(ll, lu), minOf(ul, uu))..maxOf(maxOf(ll, lu), maxOf(ul, uu))
}
