package com.eignex.klause.factor.bool.internals

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.toLong
import com.eignex.util.numbers.unaryMinus

internal class ExactBooleanSum(constants: IntegralConstants, literals: IntArray) {
    val vars: IntArray
    val coeffs: Array<BigInt>
    val bound: BigInt
    private val offset: BigInt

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
        offset = constant
        bound = shiftedBound(constants.exactBound)
    }

    fun sum(valueOf: (Int) -> Boolean): BigInt {
        var sum = BIG_ZERO
        for (k in vars.indices) if (valueOf(vars[k])) sum += coeffs[k]
        return sum
    }

    fun shiftedBound(value: BigInt): BigInt = value - offset

    fun holds(sum: BigInt, op: PbOp, bound: BigInt = this.bound): Boolean = when (op) {
        PbOp.LE -> (sum - bound).signum() <= 0
        PbOp.GE -> (sum - bound).signum() >= 0
        PbOp.EQ -> sum == bound
    }

    fun degree(sum: BigInt, op: PbOp, softCap: Int, bound: BigInt = this.bound): Int {
        if (holds(sum, op, bound)) return 0
        val residual = sum - bound
        val magnitude = if (residual.magnitudeBitLength() >= Long.SIZE_BITS) Long.MAX_VALUE
        else if (residual.signum() < 0) (-residual).toLong() else residual.toLong()
        return compressViolation(magnitude, softCap)
    }
}
