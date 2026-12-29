package com.eignex.klause.compile

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lowering.DivModRelation
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.exactLinearBounds
import com.eignex.klause.lowering.newIntExpression
import com.eignex.klause.lowering.newIntProduct
import com.eignex.klause.lowering.toWide
import com.eignex.klause.model.IntColumn
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal fun Lowering.markOpenDivision(a: Int, b: Int, relation: DivModRelation) {
    val below = problemBuilder.isOpenLower(a)
    val above = problemBuilder.isOpenUpper(a)
    val negative = intDomains[b].min < 0L
    val positive = intDomains[b].max > 0L
    val overflow = Long.MIN_VALUE in intDomains[a] && -1L in intDomains[b]
    val lower = (below && positive) || (above && negative)
    val upper = (above && positive) || (below && negative) || overflow
    markOpenInt(relation.quotient, lower, upper)
    if (problemBuilder.isOpen(b)) markOpenInt(relation.remainder, below, above)
}

internal fun Lowering.materializeOpenAffine(form: IntComb): Int {
    val wide = form.toWide()
    val lower = wide.coeffs.any { (id, c) ->
        if (c.signum() > 0) problemBuilder.isOpenLower(id) else problemBuilder.isOpenUpper(id)
    }
    val upper = wide.coeffs.any { (id, c) ->
        if (c.signum() > 0) problemBuilder.isOpenUpper(id) else problemBuilder.isOpenLower(id)
    }
    val (lo, hi) = exactLinearBounds(wide, intDomains)
    return defineOpen(lo.takeUnless { lower }, hi.takeUnless { upper }) { problemBuilder.newIntExpression(form, it) }
}

internal fun Lowering.liftOpenProduct(a: Int, b: Int): IntColumn {
    val x = intDomains[a]
    val y = intDomains[b]
    val first = bigIntOf(x.min) * bigIntOf(y.min)
    val second = bigIntOf(x.min) * bigIntOf(y.max)
    val third = bigIntOf(x.max) * bigIntOf(y.min)
    val last = bigIntOf(x.max) * bigIntOf(y.max)
    val lower = minOf(minOf(first, second), minOf(third, last))
    val upper = maxOf(maxOf(first, second), maxOf(third, last))
    // The box corners determine only the sides that neither operand can drive to infinity.
    val lo = lower.takeUnless { fallsWithoutBound(a, b) || fallsWithoutBound(b, a) }
    val hi = upper.takeUnless { growsWithoutBound(a, b) || growsWithoutBound(b, a) }
    return IntColumn(defineOpen(lo, hi) { problemBuilder.newIntProduct(a, b, it) })
}

private fun Lowering.fallsWithoutBound(x: Int, y: Int): Boolean =
    (problemBuilder.isOpenLower(x) && intDomains[y].max > 0L) ||
        (problemBuilder.isOpenUpper(x) && intDomains[y].min < 0L)

private fun Lowering.growsWithoutBound(x: Int, y: Int): Boolean =
    (problemBuilder.isOpenLower(x) && intDomains[y].min < 0L) ||
        (problemBuilder.isOpenUpper(x) && intDomains[y].max > 0L)

private inline fun Lowering.defineOpen(lo: BigInt?, hi: BigInt?, define: (IntDomain) -> Int): Int {
    val lower = lo?.takeIf { it.fitsLong() }?.toLongExact()
    val upper = hi?.takeIf { it.fitsLong() }?.toLongExact()
    val result = define(IntDomain(lower ?: Long.MIN_VALUE, upper ?: Long.MAX_VALUE))
    markOpenInt(result, lower == null, upper == null)
    return result
}
