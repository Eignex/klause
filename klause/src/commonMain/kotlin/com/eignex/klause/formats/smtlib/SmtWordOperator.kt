package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.theory.smt.LazyBvOpKind
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.toLongExact

// A bit-vector operator over words of one width, stated by the circuit it applies. Without a kind it only complements
// its operand. An associative operator folds its operands, [swapped] exchanges them, and [negated] complements the
// result.
internal class SmtWordOperator(
    private val kind: LazyBvOpKind?,
    private val associative: Boolean = false,
    private val swapped: Boolean = false,
    private val negated: Boolean = false,
) {
    val commutative: Boolean get() = kind != null && kind.commutative

    // Whether the operator answers a bit as a word of width one rather than as a truth value.
    val singleBit: Boolean
        get() = kind == LazyBvOpKind.COMP || kind == LazyBvOpKind.REDOR || kind == LazyBvOpKind.REDAND

    val predicate: Boolean get() = kind != null && kind.predicate && !singleBit

    fun admits(operandCount: Int): Boolean = when {
        kind == null || kind.unary -> operandCount == 1
        associative -> operandCount >= 2
        else -> operandCount == 2
    }

    // The bits of the operator, where a predicate has a single one. A unary kind gets an empty second word.
    inline fun <T> build(
        operands: List<List<T>>,
        complement: (List<T>) -> List<T>,
        word: (LazyBvOpKind, List<T>, List<T>) -> List<T>,
    ): List<T> {
        if (kind == null) return complement(operands[0])
        val value = when {
            associative -> operands.reduce { left, right -> word(kind, left, right) }
            swapped -> word(kind, operands[1], operands[0])
            else -> word(kind, operands[0], operands.getOrNull(1).orEmpty())
        }
        return if (negated) complement(value) else value
    }
}

internal val SMT_WORD_OPERATORS: Map<String, SmtWordOperator> = mapOf(
    "bvnot" to SmtWordOperator(null),
    "bvneg" to SmtWordOperator(LazyBvOpKind.NEG),
    "bvnego" to SmtWordOperator(LazyBvOpKind.NEGO),
    "bvredor" to SmtWordOperator(LazyBvOpKind.REDOR),
    "bvredand" to SmtWordOperator(LazyBvOpKind.REDAND),
    "bvand" to SmtWordOperator(LazyBvOpKind.AND, associative = true),
    "bvor" to SmtWordOperator(LazyBvOpKind.OR, associative = true),
    "bvxor" to SmtWordOperator(LazyBvOpKind.XOR, associative = true),
    "bvnand" to SmtWordOperator(LazyBvOpKind.AND, negated = true),
    "bvnor" to SmtWordOperator(LazyBvOpKind.OR, negated = true),
    "bvxnor" to SmtWordOperator(LazyBvOpKind.XOR, negated = true),
    "bvadd" to SmtWordOperator(LazyBvOpKind.ADD, associative = true),
    "bvsub" to SmtWordOperator(LazyBvOpKind.SUB),
    "bvmul" to SmtWordOperator(LazyBvOpKind.MUL, associative = true),
    "bvudiv" to SmtWordOperator(LazyBvOpKind.UDIV),
    "bvurem" to SmtWordOperator(LazyBvOpKind.UREM),
    "bvsdiv" to SmtWordOperator(LazyBvOpKind.SDIV),
    "bvsrem" to SmtWordOperator(LazyBvOpKind.SREM),
    "bvsmod" to SmtWordOperator(LazyBvOpKind.SMOD),
    "bvshl" to SmtWordOperator(LazyBvOpKind.SHL),
    "bvlshr" to SmtWordOperator(LazyBvOpKind.LSHR),
    "bvashr" to SmtWordOperator(LazyBvOpKind.ASHR),
    "bvcomp" to SmtWordOperator(LazyBvOpKind.COMP),
    "bvult" to SmtWordOperator(LazyBvOpKind.ULT),
    "bvule" to SmtWordOperator(LazyBvOpKind.ULT, swapped = true, negated = true),
    "bvugt" to SmtWordOperator(LazyBvOpKind.ULT, swapped = true),
    "bvuge" to SmtWordOperator(LazyBvOpKind.ULT, negated = true),
    "bvslt" to SmtWordOperator(LazyBvOpKind.SLT),
    "bvsle" to SmtWordOperator(LazyBvOpKind.SLT, swapped = true, negated = true),
    "bvsgt" to SmtWordOperator(LazyBvOpKind.SLT, swapped = true),
    "bvsge" to SmtWordOperator(LazyBvOpKind.SLT, negated = true),
    "bvuaddo" to SmtWordOperator(LazyBvOpKind.UADDO),
    "bvsaddo" to SmtWordOperator(LazyBvOpKind.SADDO),
    "bvusubo" to SmtWordOperator(LazyBvOpKind.ULT),
    "bvssubo" to SmtWordOperator(LazyBvOpKind.SSUBO),
    "bvsdivo" to SmtWordOperator(LazyBvOpKind.SDIVO),
    "bvumulo" to SmtWordOperator(LazyBvOpKind.UMULO),
    "bvsmulo" to SmtWordOperator(LazyBvOpKind.SMULO),
)

internal val SMT_WORD_TO_INT_OPERATORS: Set<String> = setOf("ubv_to_int", "sbv_to_int", "bv2nat", "bv2int")

internal fun isSmtBitVectorOperator(name: String): Boolean =
    name.startsWith("bv") || name == "concat" || name in SMT_WORD_TO_INT_OPERATORS

// The operands of a commutative operator in one order, so that both orders share a cached result.
internal inline fun <T> canonicalWords(
    commutative: Boolean,
    operands: List<List<T>>,
    compare: (T, T) -> Int,
): List<List<T>> {
    if (!commutative || operands.size != 2) return operands
    val (left, right) = operands
    var order = left.size.compareTo(right.size)
    var bit = 0
    while (order == 0 && bit < left.size) {
        order = compare(left[bit], right[bit])
        bit++
    }
    return if (order > 0) listOf(right, left) else operands
}

// Applies an indexed operator such as `(_ extract 3 0)` to one word. The indices are numerals as written, and a
// rotation takes one of any size.
internal inline fun <T> BitVectorCircuit<T>.applyIndexed(
    operator: String,
    indices: List<String>,
    word: List<T>,
    checkWidth: (Long) -> Unit,
    fail: (String) -> Nothing,
): List<T> {
    val indexCount = if (operator == "extract") 2 else 1
    if (indices.size != indexCount) fail("invalid indices of bitvector operator '$operator'")
    if (indices.any { it.isEmpty() || it.any { digit -> digit !in '0'..'9' } }) fail("invalid bitvector index")
    if (operator == "rotate_left" || operator == "rotate_right") {
        val distance = parseBigInt(indices[0]) % bigIntOf(word.size.toLong())
        return rotate(word, distance.toLongExact().toInt(), right = operator == "rotate_right")
    }
    val numbers = indices.map {
        it.toIntOrNull() ?: throw PolynomialSourceRepresentationDeclined("bitvector index exceeds representable size")
    }
    return when (operator) {
        "extract" -> {
            if (numbers[0] >= word.size || numbers[1] > numbers[0]) fail("invalid extract indices")
            extract(word, numbers[0], numbers[1])
        }
        "zero_extend", "sign_extend" -> {
            checkWidth(word.size.toLong() + numbers[0])
            extend(word, numbers[0], signed = operator == "sign_extend")
        }
        "repeat" -> {
            if (numbers[0] == 0) fail("invalid repeat count")
            checkWidth(word.size.toLong() * numbers[0])
            repeat(word, numbers[0])
        }
        else -> fail("unknown indexed bitvector operator '$operator'")
    }
}
