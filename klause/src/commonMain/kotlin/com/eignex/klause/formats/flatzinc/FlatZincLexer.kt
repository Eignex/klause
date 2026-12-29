package com.eignex.klause.formats.flatzinc

import com.eignex.klause.formats.FormatException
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

// Pulls characters from a CharReader so the source is never held as one String.
internal class FlatZincLexer(private val reader: CharReader) {
    constructor(src: String) : this(CharReader(StringCharSource(src)))

    private var line: Int = 1
    private var col: Int = 1
    private val tokenText = StringBuilder()

    private val keywords: Set<String> = setOf(
        "predicate", "constraint", "solve", "satisfy", "minimize", "maximize",
        "var", "par", "bool", "int", "float", "set", "of", "array", "true", "false",
        "output", "annotation", "any",
    )

    // Keeps returning Eof after end of input, the sentinel the parser's lookahead expects.
    fun next(): FznToken {
        skipWhitespaceAndComments()
        if (reader.eof()) return FznToken.Eof(line, col)
        return nextToken()
    }

    fun tokenize(): List<FznToken> {
        val out = ArrayList<FznToken>()
        while (true) {
            val t = next()
            out.add(t)
            if (t is FznToken.Eof) return out
        }
    }

    private fun nextToken(): FznToken {
        val startLine = line
        val startCol = col
        val c = reader.peek().toChar()
        return when {
            c.isLetter() || c == '_' -> readIdentOrKeyword(startLine, startCol)

            c.isDigit() || (
                c == '-' && reader.peek(1) >= 0 &&
                    (reader.peek(1).toChar().isDigit() || reader.peek(1) == '.'.code)
                ) ->
                readNumber(startLine, startCol)

            c == '.' && reader.peek(1) == '.'.code -> {
                advance()
                advance()
                FznToken.Punct("..", startLine, startCol)
            }

            c == ':' && reader.peek(1) == ':'.code -> {
                advance()
                advance()
                FznToken.Punct("::", startLine, startCol)
            }

            c == '"' -> readString(startLine, startCol)

            c == ',' || c == ';' || c == ':' || c == '=' ||
                c == '(' || c == ')' || c == '[' || c == ']' || c == '{' || c == '}' -> {
                advance()
                FznToken.Punct(c.toString(), startLine, startCol)
            }

            else -> throw FlatZincParseException("unexpected character '$c'", line, col)
        }
    }

    private fun readIdentOrKeyword(startLine: Int, startCol: Int): FznToken {
        val sb = tokenText.clear()
        while (true) {
            val code = reader.peek()
            if (code < 0) break
            val c = code.toChar()
            if (c != '_' && !c.isLetterOrDigit()) break
            sb.append(c)
            reader.advance()
        }
        col += sb.length
        val name = sb.toString()
        return if (name in keywords) {
            FznToken.Kw(name, startLine, startCol)
        } else {
            FznToken.Ident(name, startLine, startCol)
        }
    }

    private fun readNumber(startLine: Int, startCol: Int): FznToken {
        val sb = tokenText.clear()
        val negative = reader.peek() == '-'.code
        if (negative) {
            sb.append('-')
            advance()
        }
        val radixToken = tryReadRadixInt(negative, startLine, startCol)
        if (radixToken != null) return radixToken
        var sawDot = false
        var sawExp = false
        while (!reader.eof()) {
            val ch = reader.peek().toChar()
            when {
                ch.isDigit() -> {
                    sb.append(ch)
                    advance()
                }

                ch == '.' && !sawDot && !sawExp -> {
                    // FlatZinc range token `..` — don't consume the dot if the next char is also `.`
                    if (reader.peek(1) == '.'.code) break
                    sawDot = true
                    sb.append(ch)
                    advance()
                }

                (ch == 'e' || ch == 'E') && !sawExp -> {
                    sawExp = true
                    sb.append(ch)
                    advance()
                    if (reader.peek() == '+'.code || reader.peek() == '-'.code) {
                        sb.append(reader.peek().toChar())
                        advance()
                    }
                }

                else -> break
            }
        }
        val text = sb.toString()
        return if (sawDot || sawExp) {
            val value = text.toDoubleOrNull()
                ?: numberError("malformed float literal '$text'", startLine, startCol)
            if (!value.isFinite()) {
                numberError(
                    "float literal '$text' is outside the finite range",
                    startLine,
                    startCol,
                )
            }
            FznToken.FloatLit(value, startLine, startCol)
        } else {
            val value = text.toLongOrNull()
                ?: numberError("malformed int literal '$text'", startLine, startCol)
            FznToken.IntLit(value, startLine, startCol)
        }
    }

    private fun tryReadRadixInt(negative: Boolean, startLine: Int, startCol: Int): FznToken.IntLit? {
        val next = if (reader.peek() == '0'.code) reader.peek(1) else -1
        val radix = when (next) {
            'x'.code, 'X'.code -> HEX_RADIX
            'o'.code, 'O'.code -> OCTAL_RADIX
            else -> return null
        }
        advance()
        advance()
        return readRadixIntDigits(negative, radix, next.toChar(), startLine, startCol)
    }

    private fun readRadixIntDigits(
        negative: Boolean,
        radix: Int,
        prefixChar: Char,
        startLine: Int,
        startCol: Int,
    ): FznToken.IntLit {
        val digits = tokenText.clear()
        if (negative) digits.append('-')
        var digitCount = 0
        while (!reader.eof() && isRadixDigit(reader.peek().toChar(), radix)) {
            digits.append(reader.peek().toChar())
            digitCount++
            advance()
        }
        val body = digits.toString()
        val display = "${if (negative) "-" else ""}0$prefixChar${body.removePrefix("-")}"
        if (digitCount == 0 || (!reader.eof() && isIdentPart(reader.peek().toChar()))) {
            numberError("malformed int literal '$display'", startLine, startCol)
        }
        val value = body.toLongOrNull(radix)
            ?: numberError("malformed int literal '$display'", startLine, startCol)
        return FznToken.IntLit(value, startLine, startCol)
    }

    private fun isRadixDigit(ch: Char, radix: Int): Boolean = when (radix) {
        OCTAL_RADIX -> ch in '0'..'7'
        HEX_RADIX -> ch in '0'..'9' || ch in 'a'..'f' || ch in 'A'..'F'
        else -> false
    }

    private fun isIdentPart(ch: Char): Boolean = ch.isLetterOrDigit() || ch == '_'

    private fun numberError(message: String, line: Int, column: Int): Nothing =
        throw FlatZincParseException(message, line, column)

    private fun readString(startLine: Int, startCol: Int): FznToken {
        advance()
        val sb = tokenText.clear()
        while (!reader.eof() && reader.peek() != '"'.code) {
            if (reader.peek() == '\\'.code && reader.peek(1) >= 0) {
                advance()
                sb.append(
                    when (reader.peek().toChar()) {
                        'n' -> '\n'
                        't' -> '\t'
                        'r' -> '\r'
                        '\\' -> '\\'
                        '"' -> '"'
                        else -> reader.peek().toChar()
                    },
                )
                advance()
            } else {
                if (reader.peek() == '\n'.code) throw FlatZincParseException("unterminated string", startLine, startCol)
                sb.append(reader.peek().toChar())
                advance()
            }
        }
        if (reader.eof()) throw FlatZincParseException("unterminated string", startLine, startCol)
        advance()
        return FznToken.StringLit(sb.toString(), startLine, startCol)
    }

    private fun skipWhitespaceAndComments() {
        while (!reader.eof()) {
            when (reader.peek().toChar()) {
                ' ', '\t', '\r' -> advance()

                '\n' -> advance()

                '%' -> {
                    while (!reader.eof() && reader.peek() != '\n'.code) advance()
                }

                else -> return
            }
        }
    }

    private fun advance() {
        if (reader.peek() == '\n'.code) {
            line++
            col = 1
        } else {
            col++
        }
        reader.advance()
    }
}
