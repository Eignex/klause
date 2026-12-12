package com.eignex.klause.formats.nl

import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.formats.unsignedDecimalFraction
import com.eignex.util.numbers.BigFraction

internal class NlLines(lines: Sequence<String>) {
    private val source = lines.iterator()
    private var line = 0

    fun next(): NlLine? {
        while (source.hasNext()) {
            val text = source.next().substringBefore('#').trim()
            line++
            if (text.isNotEmpty()) return NlLine(text.splitWhitespace(), line)
        }
        return null
    }

    fun read(description: String): NlLine =
        next() ?: throw AmplNlFormatException("line $line: missing $description")
}

internal class NlLine(val fields: List<String>, private val number: Int) {
    val tag: Char get() = fields.first().first()

    fun index(offset: Int, limit: Int): Int = count(offset).also {
        if (it >= limit) error("index $it is outside the declared range")
    }

    fun recordIndex(limit: Int): Int {
        val index = fields.first().substring(1).toIntOrNull() ?: error("expected a record index")
        if (index !in 0 until limit) error("index $index is outside the declared range")
        return index
    }

    fun longCount(offset: Int): Long = fields.getOrNull(offset)?.toLongOrNull()?.takeIf { it >= 0 }
        ?: error("expected a nonnegative integer in field ${offset + 1}")

    fun count(offset: Int): Int = fields.getOrNull(offset)?.toIntOrNull()?.takeIf { it >= 0 }
        ?: error("expected a nonnegative integer in field ${offset + 1}")

    fun fraction(offset: Int, exact: Boolean): BigFraction =
        fraction(fields.getOrNull(offset) ?: error("missing numeric field"), exact)

    fun taggedFraction(exact: Boolean): BigFraction = fraction(fields.first().substring(1), exact)

    private fun fraction(text: String, exact: Boolean): BigFraction {
        if (!DECIMAL.matches(text)) error("invalid number '$text'")
        if (!exact) return text.toDoubleOrNull()?.let(BigFraction::ofDouble) ?: error("nonfinite number '$text'")
        val value = unsignedDecimalFraction(text.removePrefix("-").removePrefix("+"))
            ?: error("unsupported decimal '$text'")
        return if (text.startsWith('-')) value.negated() else value
    }

    fun size(expected: Int) {
        if (fields.size != expected) error("expected $expected fields, found ${fields.size}")
    }

    fun error(message: String): Nothing = throw AmplNlFormatException("line $number: $message")
}

private val DECIMAL = Regex("[+-]?(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:[eE][+-]?[0-9]+)?")
