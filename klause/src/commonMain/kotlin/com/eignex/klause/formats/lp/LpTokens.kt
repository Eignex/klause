package com.eignex.klause.formats.lp

internal enum class LpTokenKind { NAME, NUMBER, SYMBOL }

internal data class LpToken(val text: String, val kind: LpTokenKind, val line: Int, val firstOnLine: Boolean) {
    fun error(message: String): Nothing = throw LpFormatException("line $line: $message")
}

internal class LpTokens(lines: Sequence<String>) {
    private val lines = lines.iterator()
    private val pending = ArrayDeque<LpToken>()
    private var line = 0

    fun peek(offset: Int = 0): LpToken? {
        while (pending.size <= offset && lines.hasNext()) {
            tokenize(lines.next().substringBefore('\\'), ++line, pending)
        }
        return pending.getOrNull(offset)
    }

    fun take(): LpToken = peek()?.let { pending.removeFirst() } ?: error("unexpected end of file")

    // Only the operation position distinguishes MAX(x,y) from an indexed column like x(a,1).
    fun takeOperation(): LpToken {
        val token = take()
        val open = token.text.indexOf('(')
        if (open <= 0) return token
        val arguments = ArrayDeque<LpToken>()
        tokenize(token.text.substring(open), token.line, arguments)
        while (arguments.isNotEmpty()) pending.addFirst(arguments.removeLast().copy(firstOnLine = false))
        return token.copy(text = token.text.substring(0, open))
    }

    fun accept(text: String): Boolean {
        if (peek()?.text?.equals(text, ignoreCase = true) != true) return false
        take()
        return true
    }

    fun error(message: String): Nothing = throw LpFormatException("line ${peek()?.line ?: line}: $message")
}

private val DECIMAL = Regex("(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:[eE][+-]?[0-9]+)?")
private val DOUBLE_SYMBOLS = setOf("<=", ">=", "=<", "=>", "->", "::")
private const val SYMBOLS = "+-<>=:*^/[],()"

private fun tokenize(line: String, number: Int, output: ArrayDeque<LpToken>) {
    var start = 0
    var first = true
    while (start < line.length) {
        if (line[start].isWhitespace()) {
            start++
            continue
        }
        val decimal = DECIMAL.matchAt(line, start)
        val pair = line.substring(start, minOf(start + 2, line.length))
        val (kind, end) = when {
            decimal != null -> LpTokenKind.NUMBER to (decimal.range.last + 1)
            pair in DOUBLE_SYMBOLS -> LpTokenKind.SYMBOL to (start + 2)
            line[start] in SYMBOLS -> LpTokenKind.SYMBOL to (start + 1)
            else -> LpTokenKind.NAME to nameEnd(line, start)
        }
        output.addLast(LpToken(line.substring(start, end), kind, number, first))
        first = false
        start = end
    }
}

// Indexed column names can contain bracketed or parenthesized subscripts.
private fun nameEnd(line: String, start: Int): Int {
    var end = start + 1
    while (end < line.length && !line[end].isWhitespace()) {
        val close = when (line[end]) {
            '[' -> ']'
            '(' -> ')'
            else -> null
        }
        if (close != null) {
            val closing = line.indexOf(close, end + 1)
            if (closing < 0 || !line.substring(end + 1, closing).all { it.isLetterOrDigit() || it in "_.,$" }) break
            end = closing + 1
        } else {
            if (line[end] in SYMBOLS) break
            end++
        }
    }
    return end
}
