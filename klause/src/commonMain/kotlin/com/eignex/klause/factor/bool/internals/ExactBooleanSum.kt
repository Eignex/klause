package com.eignex.klause.factor.bool.internals

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.ExactIntSum
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLong
import com.eignex.util.numbers.unaryMinus

internal class ExactBooleanSum(constants: IntegralConstants, literals: IntArray) {
    val vars: IntArray
    val coeffs: Array<BigInt>
    val bound: BigInt
    val longCoeffs: LongArray?
    val longBound: Long

    init {
        val sums = LinkedHashMap<Int, BigInt>()
        var constant = BIG_ZERO
        for (k in literals.indices) {
            val literal = literals[k]
            val coefficient = constants.exactCoeff(k)
            val variable = Lit.variable(literal)
            val signed = if (Lit.isPositive(literal)) coefficient else -coefficient
            if (!Lit.isPositive(literal)) constant += coefficient
            sums[variable] = (sums[variable] ?: BIG_ZERO) + signed
        }
        vars = sums.keys.toIntArray()
        coeffs = sums.values.toTypedArray()
        bound = constants.exactBound - constant
        longCoeffs = if (bound.fitsLong() && coeffs.all { it.fitsLong() }) {
            LongArray(coeffs.size) { coeffs[it].toLong() }
        } else {
            null
        }
        longBound = if (longCoeffs != null) bound.toLong() else 0L
    }

    fun sumInto(target: ExactIntSum, valueOf: (Int) -> Boolean) {
        target.clear()
        for (k in vars.indices) if (valueOf(vars[k])) addTerm(target, k)
    }

    fun addTerm(target: ExactIntSum, k: Int) {
        val lc = longCoeffs
        if (lc != null) target.add(lc[k]) else target.add(coeffs[k])
    }

    fun subtractTerm(target: ExactIntSum, k: Int) {
        val lc = longCoeffs
        if (lc != null) target.subtract(lc[k]) else target.subtract(coeffs[k])
    }

    fun isNegative(k: Int): Boolean = if (longCoeffs != null) longCoeffs[k] < 0L else coeffs[k] < BIG_ZERO

    fun compareToBound(value: ExactIntSum): Int =
        if (longCoeffs != null) value.compareTo(longBound) else value.compareTo(bound)

    fun holds(value: ExactIntSum, op: PbOp): Boolean {
        val sign = compareToBound(value)
        return when (op) {
            PbOp.LE -> sign <= 0
            PbOp.GE -> sign >= 0
            PbOp.EQ -> sign == 0
        }
    }

    fun degree(value: ExactIntSum, scratch: ExactIntSum, op: PbOp, softCap: Int): Int {
        if (holds(value, op)) return 0
        scratch.copyFrom(value)
        if (longCoeffs != null) scratch.subtract(longBound) else scratch.subtract(bound)
        return compressViolation(scratch.saturatedAbsLong(), softCap)
    }
}
