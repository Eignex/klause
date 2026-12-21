package com.eignex.klause.formats.nl

import com.eignex.util.io.CharSource
import com.eignex.util.io.lineSequence
import com.eignex.util.numbers.BigFraction

internal class NlInput(val records: NlRecords, val header: NlHeader)

internal fun CharSource.readNlInput(): NlInput {
    val lines = NlLines(lineSequence())
    return NlInput(lines, lines.readHeader())
}

internal fun ByteArray.nlBytes(): NlBytes {
    var remaining: ByteArray? = this
    return NlBytes { remaining.also { remaining = null } }
}

internal fun NlBytes.readNlInput(): NlInput {
    val lines = NlLines(lines())
    val header = lines.readHeader(allowBinary = true)
    val records = header.binary?.let { NlBinaryRecords(this, it) } ?: lines
    return NlInput(records, header)
}

internal inline fun <T> NlRecords.readTerms(
    count: Int,
    binary: Boolean,
    jacobianOffsets: Boolean,
    term: (line: NlLine, coefficientField: Int) -> T,
): List<T> {
    val result = ArrayList<T>()
    val kind = if (jacobianOffsets) NlRecordKind.TERM_WITH_OFFSET else NlRecordKind.TERM
    repeat(count) {
        val line = read("linear term", kind)
        val hasOffset = jacobianOffsets && (binary || line.fields.size == 3)
        result.add(term(line, if (hasOffset) 2 else 1))
    }
    return result
}

internal data class NlBounds(
    val lower: BigFraction?,
    val upper: BigFraction?,
    val complementarity: NlComplementarity? = null,
)

internal data class NlComplementarity(val column: Int, val lower: Boolean, val upper: Boolean)

internal fun NlLine.readBounds(code: Int, exact: Boolean): NlBounds? = when (code) {
    0 -> NlBounds(fraction(1, exact), fraction(2, exact))
    1 -> NlBounds(null, fraction(1, exact))
    2 -> NlBounds(fraction(1, exact), null)
    3 -> NlBounds(null, null)
    4 -> fraction(1, exact).let { NlBounds(it, it) }
    5 -> {
        val flags = count(1)
        NlBounds(null, null, NlComplementarity(count(2) - 1, flags and 1 != 0, flags and 2 != 0))
    }
    else -> null
}
