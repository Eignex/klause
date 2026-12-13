package com.eignex.klause.formats.nl

import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.formats.unsignedDecimalFraction
import com.eignex.util.numbers.BigFraction

internal interface NlRecords {
    fun next(): NlLine?
    fun read(description: String, kind: NlRecordKind): NlLine
}

internal enum class NlRecordKind {
    BOUND,
    WORD,
    TERM,
    TERM_WITH_OFFSET,
    INTEGER_TERM,
    EXPRESSION,
}

internal class NlLines(lines: Sequence<String>) : NlRecords {
    private val source = lines.iterator()
    private var line = 0

    override fun next(): NlLine? {
        while (source.hasNext()) {
            val text = source.next().substringBefore('#').trim()
            line++
            if (text.isNotEmpty()) return NlLine(text.splitWhitespace(), "line $line")
        }
        return null
    }

    override fun read(description: String, kind: NlRecordKind): NlLine = read(description)

    fun read(description: String): NlLine =
        next() ?: throw AmplNlFormatException("line $line: missing $description")
}

internal class NlLine(
    val fields: List<String>,
    private val location: String,
    private val binaryNumbers: List<Double> = emptyList(),
    private val firstBinaryNumber: Int = 0,
) {
    val tag: Char get() = fields.first().first()

    fun index(offset: Int, limit: Int): Int = count(offset).also {
        if (it >= limit) error("index $it is outside the declared range")
    }

    fun recordIndex(limit: Int): Int {
        val index = fields.first().substring(1).toLongOrNull() ?: error("expected a record index")
        if (index < 0 || index >= limit) error("index $index is outside the declared range")
        return index.toInt()
    }

    fun longCount(offset: Int): Long = fields.getOrNull(offset)?.toLongOrNull()?.takeIf { it >= 0 }
        ?: error("expected a nonnegative integer in field ${offset + 1}")

    fun count(offset: Int): Int {
        val value = longCount(offset)
        if (value > Int.MAX_VALUE) error("integer in field ${offset + 1} exceeds the supported index range")
        return value.toInt()
    }

    fun fraction(offset: Int, exact: Boolean): BigFraction {
        binaryNumbers.getOrNull(offset - firstBinaryNumber)?.let { return checkNotNull(BigFraction.ofDouble(it)) }
        val text = fields.getOrNull(offset) ?: error("missing numeric field")
        return fraction(text, exact)
    }

    fun taggedFraction(exact: Boolean): BigFraction =
        binaryNumbers.firstOrNull()?.let { checkNotNull(BigFraction.ofDouble(it)) }
            ?: fraction(fields.first().substring(1), exact)

    fun taggedNegative(): Boolean =
        binaryNumbers.firstOrNull()?.let { it.toRawBits() < 0 } ?: fields.first().startsWith("n-")

    fun negative(offset: Int): Boolean =
        binaryNumbers.getOrNull(offset - firstBinaryNumber)?.let { it.toRawBits() < 0 }
            ?: fields[offset].startsWith('-')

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

    fun error(message: String): Nothing = throw AmplNlFormatException("$location: $message")
}

private val DECIMAL = Regex("[+-]?(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:[eE][+-]?[0-9]+)?")
