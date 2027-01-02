package com.eignex.klause.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.intDigitCodes
import com.eignex.klause.ir.structural.KeySink
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

@InternalKlauseApi
class WideAffineInt(coefficients: Map<Int, BigInt>, val constant: BigInt) {
    val coefficients: Map<Int, BigInt> = coefficients.entries.filter { it.value != BIG_ZERO }
        .sortedBy { it.key }.associate { it.key to it.value }

    init {
        require(this.coefficients.keys.all { it >= 0 })
    }

    fun evaluate(at: (Int) -> Long): BigInt = exactValue { bigIntOf(at(it)) }

    fun exactValue(at: (Int) -> BigInt): BigInt {
        var result = constant
        for ((variable, coefficient) in coefficients) result += coefficient * at(variable)
        return result
    }

    fun remap(mapping: VarRemap): WideAffineInt {
        val renamed = LinkedHashMap<Int, BigInt>()
        for ((variable, coefficient) in coefficients) {
            val target = mapping.int(variable)
            renamed[target] = (renamed[target] ?: BIG_ZERO) + coefficient
        }
        return WideAffineInt(renamed, constant)
    }

    fun comparedTo(other: WideAffineInt, sign: BigInt, op: LinearOp): LinearRow {
        val terms = LinkedHashMap(coefficients)
        for ((variable, coefficient) in other.coefficients) {
            terms[variable] = (terms[variable] ?: BIG_ZERO) - sign * coefficient
        }
        val kept = terms.filterValues { it != BIG_ZERO }
        val direction = if (op == LinearOp.GE) -BIG_ONE else BIG_ONE
        return LinearRow.ofColumns(
            kept.keys.toIntArray(),
            intArrayOf(),
            WideConstants(
                WideConsts(kept.values.map { direction * it }.toTypedArray()),
                direction * (sign * other.constant - constant),
            ),
            if (op == LinearOp.GE) LinearOp.LE else op,
        )
    }

    private val constantDigits = intDigitCodes(constant)
    private val coefficientDigits = this.coefficients.values.map(::intDigitCodes)
    val keyWeight: Int = constantDigits.size + coefficientDigits.sumOf { it.size + 1 }

    fun buildKey(sink: KeySink) {
        sink.int(coefficients.size)
        for ((index, variable) in coefficients.keys.withIndex()) {
            sink.intVar(variable)
            sink.constInts(coefficientDigits[index])
        }
        sink.constInts(constantDigits)
    }
}

// The coefficients and the constant of `Σ scale·expression`, with the variables in the order they first occur.
@InternalKlauseApi
fun scaledSum(operands: List<Pair<WideAffineInt, BigInt>>): Pair<Map<Int, BigInt>, BigInt> {
    val terms = LinkedHashMap<Int, BigInt>()
    var constant = BIG_ZERO
    for ((expression, scale) in operands) {
        constant += expression.constant * scale
        for ((variable, coefficient) in expression.coefficients) {
            terms[variable] = (terms[variable] ?: BIG_ZERO) + coefficient * scale
        }
    }
    return terms to constant
}
