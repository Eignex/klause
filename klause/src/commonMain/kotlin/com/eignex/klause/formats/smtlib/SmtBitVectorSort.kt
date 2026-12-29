package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined

internal fun smtBitVectorBuiltinSort(head: SExpr, arguments: List<SmtSort>): SmtSort? = when (head) {
    is SExpr.Atom -> smtBitVectorOperatorSort(smtSymbol(head.text), arguments)
    is SExpr.SList -> smtIndexedBitVectorSort(head, arguments)
}

internal fun smtBitVectorLiteralSort(text: String): SmtSort? {
    val radix = when {
        text.startsWith("#b") -> 2
        text.startsWith("#x") -> 16
        else -> return null
    }
    val digits = text.drop(2)
    if (digits.isEmpty() || digits.any {
            if (radix == 2) it != '0' && it != '1' else it !in '0'..'9' && it !in 'a'..'f' && it !in 'A'..'F'
        }) smtUnsupported("invalid bitvector literal")
    val width = digits.length.toLong() * if (radix == 2) 1 else 4
    if (width > Int.MAX_VALUE) {
        throw PolynomialSourceRepresentationDeclined("bitvector literal width exceeds representable size")
    }
    return SmtSort.BitVector(width.toInt())
}

internal fun smtConstantSort(text: String): SmtSort? = smtBitVectorLiteralSort(text) ?: when {
    text == "true" || text == "false" -> SmtSort.Bool
    text == "pi" || '.' in text -> SmtSort.Real
    text.isNotEmpty() && text.all { it in '0'..'9' } -> SmtSort.Int
    else -> null
}

internal fun smtBitVectorOperatorSort(operator: String, arguments: List<SmtSort>): SmtSort? {
    val first = arguments.firstOrNull() as? SmtSort.BitVector ?: return null
    if (operator == "concat") {
        val second = arguments.getOrNull(1) as? SmtSort.BitVector ?: return null
        if (arguments.size != 2) return null
        return bitVectorSort(first.width.toLong() + second.width)
    }
    if (arguments.any { it != first }) return null
    if (operator in SMT_WORD_TO_INT_OPERATORS) return if (arguments.size == 1) SmtSort.Int else null
    val word = SMT_WORD_OPERATORS[operator] ?: return null
    return when {
        !word.admits(arguments.size) -> null
        word.predicate -> SmtSort.Bool
        word.singleBit -> SmtSort.BitVector(1)
        else -> first
    }
}

internal fun smtIndexedBitVectorSort(indexed: SExpr.SList, arguments: List<SmtSort>): SmtSort? {
    if (indexed.headText != "_") return null
    val operator = (indexed.items.getOrNull(1) as? SExpr.Atom)?.text?.let(::smtSymbol) ?: return null
    val indices = indexed.items.drop(2).map {
        val text = (it as? SExpr.Atom)?.text ?: return null
        if (text.isEmpty() || text.any { digit -> digit !in '0'..'9' }) return null
        text
    }
    if (operator.startsWith("bv") && operator.drop(2).let {
            it.isNotEmpty() && it.all { digit -> digit in '0'..'9' }
        }) {
        if (arguments.isNotEmpty() || indices.size != 1) return null
        val sort = bitVectorSort(parsePositiveWidth(indices[0]) ?: return null) ?: return null
        if (!smtBitVectorNumeralFitsWidth(operator.drop(2), sort.width)) return null
        return sort
    }
    if (operator == "int_to_bv" || operator == "int2bv") {
        if (arguments != listOf(SmtSort.Int) || indices.size != 1) return null
        return bitVectorSort(parsePositiveWidth(indices[0]) ?: return null)
    }
    val value = arguments.singleOrNull() as? SmtSort.BitVector ?: return null
    if (operator == "rotate_left" || operator == "rotate_right") return if (indices.size == 1) value else null
    val numbers = indices.map { parseIndex(it) }
    return when (operator) {
        "extract" -> if (numbers.size == 2 && numbers[0] < value.width && numbers[0] >= numbers[1]) {
            bitVectorSort(numbers[0] - numbers[1] + 1)
        } else null
        "zero_extend", "sign_extend" -> if (numbers.size == 1) {
            if (numbers[0] > Int.MAX_VALUE.toLong() - value.width) {
                throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
            }
            bitVectorSort(value.width + numbers[0])
        } else null
        "repeat" -> if (numbers.size == 1 && numbers[0] > 0) {
            if (numbers[0] > Int.MAX_VALUE.toLong() / value.width) {
                throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
            }
            bitVectorSort(value.width * numbers[0])
        } else null
        else -> null
    }
}

private fun parsePositiveWidth(text: String): Long? {
    if (text.all { it == '0' }) return null
    return text.toLongOrNull()
        ?: throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
}

private fun parseIndex(text: String): Long = text.toLongOrNull()
    ?: throw PolynomialSourceRepresentationDeclined("bitvector index exceeds representable size")

private fun bitVectorSort(width: Long): SmtSort.BitVector? = when {
    width <= 0L -> null
    width > Int.MAX_VALUE.toLong() ->
        throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
    else -> SmtSort.BitVector(width.toInt())
}
