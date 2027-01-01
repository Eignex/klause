package com.eignex.klause.formats

import com.eignex.util.io.CharReader

internal abstract class ZincLexer(protected val reader: CharReader, private val outputModel: Boolean) {
    protected var line = 1
        private set
    protected var col = 1
        private set
    protected val text = StringBuilder()

    protected fun peek(offset: Int = 0): Char = reader.peek(offset).toChar()

    protected fun take(): Char {
        val c = peek()
        reader.advance()
        if (c == '\n') {
            line++
            col = 1
        } else col++
        return c
    }

    protected fun skipSpace() {
        while (!reader.eof()) {
            val c = peek()
            when {
                c == '%' -> while (!reader.eof() && peek() != '\n') take()
                c == ' ' || c == '\t' || c == '\r' || c == '\n' || (outputModel && c.isWhitespace()) -> take()
                else -> return
            }
        }
    }

    protected fun word(): String {
        while (true) {
            val c = peek()
            if (c != '_' && !c.isLetterOrDigit()) break
            text.append(c)
            reader.advance()
            col++
        }
        return text.toString()
    }

    protected fun quoted(): String? {
        val quote = take()
        text.clear()
        while (!reader.eof() && peek() != '\n') {
            val c = take()
            if (c == quote) return text.toString()
            if (c == '\\' && !reader.eof()) {
                val escaped = take()
                text.append(if (quote == '"') stringEscape(escaped) else escaped)
            } else text.append(c)
        }
        return null
    }

    private fun stringEscape(c: Char): Char = when (c) {
        'n' -> '\n'
        't' -> '\t'
        'r' -> '\r'
        else -> c
    }

    private fun digits() {
        while (peek().isDigit()) text.append(take())
    }

    // FlatZinc validates the entire literal. OZN only consumes a fraction or exponent with digits.
    protected fun decimal(): Boolean {
        digits()
        val fraction = peek() == '.' && (if (outputModel) peek(1).isDigit() else peek(1) != '.')
        if (fraction) {
            text.append(take())
            digits()
        }
        if (peek() != 'E' && peek() != 'e') return fraction
        val signed = peek(1) == '-' || peek(1) == '+'
        if (outputModel && !peek(if (signed) 2 else 1).isDigit()) return fraction
        text.append(take())
        if (signed) text.append(take())
        digits()
        return true
    }
}
