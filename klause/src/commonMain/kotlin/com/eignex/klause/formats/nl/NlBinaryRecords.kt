package com.eignex.klause.formats.nl

import com.eignex.util.numbers.BigFraction

internal class NlBinaryRecords(private val bytes: NlBytes, private val littleEndian: Boolean) : NlRecords {
    override fun next(): NlLine? {
        val location = bytes.location
        val tag = bytes.next()?.toChar() ?: return null
        val fields = when (tag) {
            'C', 'L', 'k', 'K', 'x', 'd' -> listOf(taggedWord(tag))
            'O', 'J', 'G' -> listOf(taggedWord(tag), word().toString())
            'V' -> listOf(taggedWord(tag), word().toString(), word().toString())
            'S' -> listOf(taggedWord(tag), word().toString(), name())
            else -> listOf(tag.toString())
        }
        return NlLine(fields, location)
    }

    override fun read(description: String, kind: NlRecordKind): NlLine {
        val location = bytes.location
        return when (kind) {
            NlRecordKind.BOUND -> bound(location)
            NlRecordKind.WORD -> NlLine(listOf(word().toString()), location)
            NlRecordKind.TERM -> NlLine(listOf(word().toString(), ""), location, listOf(real()), 1)
            NlRecordKind.INTEGER_TERM -> NlLine(listOf(word().toString(), word().toString()), location)
            NlRecordKind.EXPRESSION -> expression(location, description)
        }
    }

    private fun bound(location: String): NlLine = when (val code = bytes.read().toChar().toString()) {
        "0" -> NlLine(listOf(code, "", ""), location, listOf(real(), real()), 1)
        "1", "2", "4" -> NlLine(listOf(code, ""), location, listOf(real()), 1)
        "5" -> NlLine(listOf(code, word().toString(), word().toString()), location)
        else -> NlLine(listOf(code), location)
    }

    private fun expression(location: String, description: String): NlLine {
        val tag = bytes.next()?.toChar() ?: throw AmplNlFormatException("$location: missing $description")
        return when (tag) {
            'v', 'o', 'l' -> NlLine(listOf(taggedWord(tag)), location)
            's' -> NlLine(listOf("$tag${bits(2).toShort()}"), location)
            'n' -> NlLine(listOf(tag.toString()), location, listOf(real()))
            else -> NlLine(listOf(tag.toString()), location)
        }
    }

    private fun taggedWord(tag: Char): String = "$tag${word()}"
    private fun word(): Int = bits(4).toInt()

    private fun real(): BigFraction = BigFraction.ofDouble(Double.fromBits(bits(8)))
        ?: bytes.error("nonfinite binary NL number")

    private fun name(): String {
        val length = word()
        if (length < 0) bytes.error("invalid binary NL name length")
        return buildString {
            repeat(length) { append(bytes.read().toChar()) }
        }
    }

    private fun bits(size: Int): Long {
        var result = 0L
        for (index in 0 until size) {
            val shift = if (littleEndian) index else size - index - 1
            result = result or (bytes.read().toLong() shl (8 * shift))
        }
        return result
    }
}

internal class NlBytes(private val chunk: () -> ByteArray?) {
    private var buffer = ByteArray(0)
    private var index = 0
    private var offset = 0L

    val location: String get() = "byte $offset"

    fun next(): Int? {
        while (index == buffer.size) {
            buffer = chunk() ?: return null
            index = 0
        }
        offset++
        return buffer[index++].toInt() and 0xff
    }

    fun read(): Int = next() ?: error("unexpected end of binary NL input")

    fun lines(): Sequence<String> = sequence {
        val line = StringBuilder()
        while (true) {
            when (val byte = next()) {
                null -> {
                    if (line.isNotEmpty()) yield(line.toString().removeSuffix("\r"))
                    return@sequence
                }

                10 -> {
                    yield(line.toString().removeSuffix("\r"))
                    line.clear()
                }

                else -> line.append(byte.toChar())
            }
        }
    }

    fun error(message: String): Nothing = throw AmplNlFormatException("$location: $message")
}
