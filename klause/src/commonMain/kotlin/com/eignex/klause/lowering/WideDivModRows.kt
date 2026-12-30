package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.ir.LinearOp
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.negate
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

internal fun wideAffineRow(expression: WideAffineInt, op: LinearOp, bound: BigInt): Linear =
    wideLinearRow(listOf(expression to BIG_ONE), op, bound)

private fun wideLinearRow(operands: List<Pair<WideAffineInt, BigInt>>, op: LinearOp, bound: BigInt): Linear {
    val terms = LinkedHashMap<Int, BigInt>()
    var constant = BIG_ZERO
    for ((expression, scale) in operands) {
        constant += expression.constant * scale
        for ((variable, coefficient) in expression.coefficients) {
            terms[variable] = (terms[variable] ?: BIG_ZERO) + coefficient * scale
        }
    }
    return Linear(terms.keys.toIntArray(), terms.values.toTypedArray(), op, bound - constant)
}

internal fun wideDivModRows(factor: DivMod): List<Linear> {
    val dividend = checkNotNull(factor.wideDividend)
    val quotient = checkNotNull(factor.wideQuotient)
    val remainder = checkNotNull(factor.wideRemainder)
    val divisor = checkNotNull(factor.constantDivisor)
    val limit = divisor.abs() - BIG_ONE
    val lowerRemainder = if (factor.convention == DivisionConvention.EUCLIDEAN) BIG_ZERO else limit.negate()
    return listOf(
        wideLinearRow(
            listOf(dividend to BIG_ONE, quotient to divisor.negate(), remainder to BIG_ONE.negate()),
            LinearOp.EQ,
            BIG_ZERO,
        ),
        wideAffineRow(remainder, LinearOp.GE, lowerRemainder),
        wideAffineRow(remainder, LinearOp.LE, limit),
    )
}
