package com.eignex.klause.formats.smtlib

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal fun evaluateSmtBitVector(
    operator: String,
    indices: List<Int>,
    arguments: List<SmtValue>,
    checkpoint: (Long) -> Unit,
): SmtValue {
    checkpoint(1)
    if (operator == "int_to_bv" || operator == "int2bv") {
        return fixedWord(parseBigInt((arguments.single() as SmtValue.Integer).value), indices.single(), checkpoint)
    }
    val words = arguments.map { (it as? SmtValue.BitVector)?.bits ?: smtUnsupported("expected a bitvector") }
    val leftBits = words.first()
    val rightBits = words.getOrElse(1) { leftBits }
    val width = leftBits.length
    val modulus = BIG_ONE shl width
    fun number(bits: String) = readWord(bits.length, checkpoint) { bits[it] == '1' }
    val left = number(leftBits)
    val right = number(rightBits)
    fun signed(value: BigInt, bits: String): BigInt = if (bits.first() == '1') value - modulus else value
    fun signedOverflow(value: BigInt): Boolean = value < -(modulus shr 1) || value >= modulus shr 1
    val predicate = when (operator) {
        "bvult" -> left < right
        "bvule" -> left <= right
        "bvugt" -> left > right
        "bvuge" -> left >= right
        "bvslt" -> signed(left, leftBits) < signed(right, rightBits)
        "bvsle" -> signed(left, leftBits) <= signed(right, rightBits)
        "bvsgt" -> signed(left, leftBits) > signed(right, rightBits)
        "bvsge" -> signed(left, leftBits) >= signed(right, rightBits)
        "bvnego" -> signed(left, leftBits) == -(modulus shr 1)
        "bvuaddo" -> left + right >= modulus
        "bvsaddo" -> signedOverflow(signed(left, leftBits) + signed(right, rightBits))
        "bvusubo" -> left < right
        "bvssubo" -> signedOverflow(signed(left, leftBits) - signed(right, rightBits))
        "bvsdivo" -> signed(left, leftBits) == -(modulus shr 1) && signed(right, rightBits) == -BIG_ONE
        "bvumulo" -> left * right >= modulus
        "bvsmulo" -> signedOverflow(signed(left, leftBits) * signed(right, rightBits))
        else -> null
    }
    if (predicate != null) return SmtValue.Boolean(predicate)
    if (operator in SMT_WORD_TO_INT_OPERATORS) {
        return SmtValue.Integer((if (operator == "sbv_to_int") signed(left, leftBits) else left).toString())
    }
    val expected = when (operator) {
        "bvnot" -> modulus - BIG_ONE - left
        "bvneg" -> -left
        "bvand" -> readWord(width, checkpoint) { i -> words.all { it[i] == '1' } }
        "bvor" -> readWord(width, checkpoint) { i -> words.any { it[i] == '1' } }
        "bvxor" -> readWord(width, checkpoint) { i -> words.count { it[i] == '1' } % 2 == 1 }
        "bvnand" -> readWord(width, checkpoint) { leftBits[it] == '0' || rightBits[it] == '0' }
        "bvnor" -> readWord(width, checkpoint) { leftBits[it] == '0' && rightBits[it] == '0' }
        "bvxnor" -> readWord(width, checkpoint) { leftBits[it] == rightBits[it] }
        "bvadd" -> words.fold(BIG_ZERO) { acc, bits -> acc + number(bits) }
        "bvsub" -> left - right
        "bvmul" -> words.fold(BIG_ONE) { acc, bits -> acc * number(bits) }
        "bvudiv" -> if (right == BIG_ZERO) modulus - BIG_ONE else left / right
        "bvurem" -> if (right == BIG_ZERO) left else left % right
        "bvsdiv" -> {
            val a = signed(left, leftBits)
            val b = signed(right, rightBits)
            if (b == BIG_ZERO) if (a < BIG_ZERO) BIG_ONE else -BIG_ONE else a / b
        }
        "bvsrem", "bvsmod" -> {
            val a = signed(left, leftBits)
            val b = signed(right, rightBits)
            val remainder = if (b == BIG_ZERO) a else a % b
            if (operator == "bvsmod" && remainder != BIG_ZERO && (a < BIG_ZERO) != (b < BIG_ZERO)) {
                remainder + b
            } else remainder
        }
        "bvshl" -> if (right >= bigIntOf(width)) BIG_ZERO else left shl right.toLongExact().toInt()
        "bvlshr" -> if (right >= bigIntOf(width)) BIG_ZERO else left shr right.toLongExact().toInt()
        "bvashr" -> {
            val a = signed(left, leftBits)
            if (right >= bigIntOf(width)) {
                if (a < BIG_ZERO) -BIG_ONE else BIG_ZERO
            } else a shr right.toLongExact().toInt()
        }
        "bvcomp" -> if (left == right) BIG_ONE else BIG_ZERO
        "bvredor" -> if ('1' in leftBits) BIG_ONE else BIG_ZERO
        "bvredand" -> if ('0' !in leftBits) BIG_ONE else BIG_ZERO
        "concat" -> (left shl rightBits.length) + right
        "extract" -> left shr indices[1]
        "zero_extend" -> left
        "sign_extend" -> signed(left, leftBits)
        "repeat" -> {
            var value = BIG_ZERO
            repeat(indices[0]) {
                checkpoint(1)
                value = (value shl width) + left
            }
            value
        }
        "rotate_left", "rotate_right" -> {
            val distance = indices[0]
            if (operator == "rotate_left") (left shl distance) + (left shr (width - distance))
            else (left shr distance) + ((left % (BIG_ONE shl distance)) shl (width - distance))
        }
        else -> error("unexpected bitvector operation '$operator'")
    }
    val outputWidth = when (operator) {
        "bvcomp", "bvredor", "bvredand" -> 1
        "concat" -> width + rightBits.length
        "extract" -> indices[0] - indices[1] + 1
        "zero_extend", "sign_extend" -> width + indices[0]
        "repeat" -> width * indices[0]
        else -> width
    }
    return fixedWord(expected, outputWidth, checkpoint)
}

private inline fun readWord(width: Int, checkpoint: (Long) -> Unit, bit: (Int) -> Boolean): BigInt {
    var value = BIG_ZERO
    for (i in 0 until width) {
        checkpoint(1)
        value = (value shl 1) + if (bit(i)) BIG_ONE else BIG_ZERO
    }
    return value
}

private fun fixedWord(value: BigInt, width: Int, checkpoint: (Long) -> Unit): SmtValue.BitVector {
    val range = BIG_ONE shl width
    val remainder = value % range
    var normalized = if (remainder < BIG_ZERO) remainder + range else remainder
    return SmtValue.BitVector(buildString {
        repeat(width) {
            checkpoint(1)
            append(if (normalized % bigIntOf(2) != BIG_ZERO) '1' else '0')
            normalized /= bigIntOf(2)
        }
        reverse()
    })
}
