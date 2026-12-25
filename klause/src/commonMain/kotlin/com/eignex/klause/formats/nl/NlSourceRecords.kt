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

internal data class NlSyntaxBounds(
    val lower: NlNumber?,
    val upper: NlNumber?,
    val complementarity: NlComplementarity? = null,
)

internal data class NlComplementarity(val column: Int, val lower: Boolean, val upper: Boolean)

internal fun NlLine.readBounds(code: Int, exact: Boolean, checkpoint: (Long) -> Unit = {}): NlBounds? = when (code) {
    0 -> NlBounds(fraction(1, exact, checkpoint), fraction(2, exact, checkpoint))
    1 -> NlBounds(null, fraction(1, exact, checkpoint))
    2 -> NlBounds(fraction(1, exact, checkpoint), null)
    3 -> NlBounds(null, null)
    4 -> fraction(1, exact, checkpoint).let { NlBounds(it, it) }
    5 -> {
        val flags = count(1)
        NlBounds(null, null, NlComplementarity(count(2) - 1, flags and 1 != 0, flags and 2 != 0))
    }
    else -> null
}

internal fun NlLine.readSyntaxBounds(code: Int, exact: Boolean): NlSyntaxBounds? = when (code) {
    0 -> NlSyntaxBounds(number(1, exact), number(2, exact))
    1 -> NlSyntaxBounds(null, number(1, exact))
    2 -> NlSyntaxBounds(number(1, exact), null)
    3 -> NlSyntaxBounds(null, null)
    4 -> number(1, exact).let { NlSyntaxBounds(it, it) }
    5 -> {
        val flags = count(1)
        NlSyntaxBounds(null, null, NlComplementarity(count(2) - 1, flags and 1 != 0, flags and 2 != 0))
    }
    else -> null
}

// `k` lists cumulative column counts and `K` individual ones; neither affects the point set.
internal fun NlRecords.skipColumnCounts(record: NlLine, header: NlHeader) {
    record.size(1)
    val count = record.taggedInt()
    if (count != header.variables - 1 || count < 0) record.error("invalid Jacobian column count")
    repeat(count) {
        val size = read("Jacobian column size", NlRecordKind.WORD)
        size.size(1)
        size.longCount(0)
    }
}

internal fun NlRecords.skipGuess(record: NlLine, header: NlHeader, exact: Boolean) {
    record.size(1)
    val limit = if (record.tag == 'x') header.variables else header.rows
    val count = record.taggedInt()?.takeIf { it in 0..limit } ?: record.error("invalid number of initial guesses")
    repeat(count) {
        val guess = read("initial guess", NlRecordKind.TERM)
        guess.size(2)
        guess.index(0, limit)
        guess.validateNumber(1, exact)
    }
}

// These suffixes only guide search. Any other one, such as an SOS declaration, can change the feasible set.
internal fun NlLine.isAdvisorySuffix(): Boolean {
    size(3)
    return fields[2] in ADVISORY_SUFFIXES
}

internal fun NlRecords.skipSuffix(record: NlLine, header: NlHeader, exact: Boolean) {
    record.size(3)
    val kind = record.taggedInt()?.takeIf { it in 0..7 } ?: record.error("invalid suffix kind")
    val limit = when (kind and 3) {
        0 -> header.variables
        1 -> header.rows + header.logicalRows
        2 -> header.objectives
        else -> 1
    }
    val valueKind = if (kind and 4 == 0) NlRecordKind.INTEGER_TERM else NlRecordKind.TERM
    repeat(record.count(1)) {
        val entry = read("suffix value", valueKind)
        entry.size(2)
        entry.index(0, limit)
        entry.validateNumber(1, exact)
    }
}

private fun NlLine.taggedInt(): Int? = fields.first().substring(1).toIntOrNull()

private val ADVISORY_SUFFIXES = setOf("priority", "direction", "sstatus")
