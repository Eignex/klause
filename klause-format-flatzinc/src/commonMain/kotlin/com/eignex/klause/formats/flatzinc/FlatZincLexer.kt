package com.eignex.klause.formats.flatzinc

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.ZincLexer
import com.eignex.util.io.CharReader
import com.eignex.util.io.StringCharSource

internal sealed interface FznToken {
    val line: Int
    val col: Int

    data class Kw(val keyword: String, override val line: Int, override val col: Int) : FznToken
    data class Ident(val name: String, override val line: Int, override val col: Int) : FznToken
    data class IntLit(val value: Long, override val line: Int, override val col: Int) : FznToken
    data class FloatLit(val value: Double, override val line: Int, override val col: Int) : FznToken
    data class StringLit(val value: String, override val line: Int, override val col: Int) : FznToken

    data class Punct(val symbol: String, override val line: Int, override val col: Int) : FznToken
    data class Eof(override val line: Int, override val col: Int) : FznToken
}

/** Thrown on malformed FlatZinc with source location. */
open class FlatZincParseException(message: String, sourceLine: Int, sourceCol: Int) :
    FormatException("FlatZinc", "$message (at $sourceLine:$sourceCol)")

/** Thrown on well-formed FlatZinc that uses a construct klause does not support, so a caller can tell a model
 *  klause declines from a malformed one. */
class UnsupportedFlatZincException(message: String, sourceLine: Int, sourceCol: Int) :
    FlatZincParseException(message, sourceLine, sourceCol)

private const val OCTAL_RADIX = 8
private const val HEX_RADIX = 16
private val SINGLE_PUNCT = ",;:=()[]{}".associateWith { it.toString() }

// Pulls characters from a CharReader so the source is never held as one String.
internal class FlatZincLexer(reader: CharReader) : ZincLexer(reader, outputModel = false) {
    constructor(src: String) : this(CharReader(StringCharSource(src)))

    private val keywords: Set<String> = setOf(
        "predicate", "constraint", "solve", "satisfy", "minimize", "maximize",
        "var", "par", "bool", "int", "float", "set", "of", "array", "true", "false",
        "output", "annotation", "any",
    )

    // Keeps returning Eof after end of input, the sentinel the parser's lookahead expects.
    fun next(): FznToken {
        skipSpace()
        val start = line
        val column = col
        if (reader.eof()) return FznToken.Eof(start, column)
        val c = peek()
        return when {
            c.isLetter() || c == '_' -> {
                text.clear()
                val name = word()
                if (name in keywords) FznToken.Kw(name, start, column) else FznToken.Ident(name, start, column)
            }
            c.isDigit() || (c == '-' && (peek(1).isDigit() || peek(1) == '.')) -> readNumber(column)
            c == '"' -> FznToken.StringLit(
                quoted() ?: throw FlatZincParseException("unterminated string", start, column), start, column,
            )
            (c == '.' || c == ':') && peek(1) == c -> {
                repeat(2) { take() }
                FznToken.Punct(if (c == '.') ".." else "::", start, column)
            }
            c in SINGLE_PUNCT -> FznToken.Punct(SINGLE_PUNCT.getValue(take()), start, column)
            else -> throw FlatZincParseException("unexpected character '$c'", start, column)
        }
    }

    fun tokenize(): List<FznToken> {
        val out = ArrayList<FznToken>()
        while (true) {
            val t = next()
            out.add(t)
            if (t is FznToken.Eof) return out
        }
    }

    private fun readNumber(column: Int): FznToken {
        text.clear()
        if (peek() == '-') text.append(take())
        if (peek() == '0') {
            when (peek(1)) {
                'x', 'X' -> return radixInt(HEX_RADIX, column)
                'o', 'O' -> return radixInt(OCTAL_RADIX, column)
            }
        }
        val floating = decimal()
        val literal = text.toString()
        if (!floating) {
            val value = literal.toLongOrNull()
                ?: malformed("int", literal, column)
            return FznToken.IntLit(value, line, column)
        }
        val value = literal.toDoubleOrNull()
            ?: malformed("float", literal, column)
        if (!value.isFinite()) {
            throw FlatZincParseException("float literal '$literal' is outside the finite range", line, column)
        }
        return FznToken.FloatLit(value, line, column)
    }

    private fun malformed(kind: String, literal: String, column: Int): Nothing =
        throw FlatZincParseException("malformed $kind literal '$literal'", line, column)

    private fun radixInt(radix: Int, column: Int): FznToken.IntLit {
        take()
        val prefix = take()
        while (isRadixDigit(peek(), radix)) text.append(take())
        val body = text.toString()
        val value = body.toLongOrNull(radix)
        if (value == null || peek().isLetterOrDigit() || peek() == '_') {
            val display = if (body.startsWith('-')) "-0$prefix${body.drop(1)}" else "0$prefix$body"
            malformed("int", display, column)
        }
        return FznToken.IntLit(value, line, column)
    }

    private fun isRadixDigit(ch: Char, radix: Int): Boolean = when (radix) {
        OCTAL_RADIX -> ch in '0'..'7'
        HEX_RADIX -> ch in '0'..'9' || ch in 'a'..'f' || ch in 'A'..'F'
        else -> false
    }
}
