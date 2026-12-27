package com.eignex.klause.formats.lp

import com.eignex.klause.formats.scanUnsignedDecimalEnd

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

private fun isLpSymbol(c: Char): Boolean = when (c) {
    '+', '-', '<', '>', '=', ':', '*', '^', '/', '[', ']', ',', '(', ')' -> true
    else -> false
}

private fun isDoubleSymbol(first: Char, second: Char): Boolean = when (first) {
    '<' -> second == '='
    '>' -> second == '='
    '=' -> second == '<' || second == '>'
    '-' -> second == '>'
    ':' -> second == ':'
    else -> false
}

private fun tokenize(line: String, number: Int, output: ArrayDeque<LpToken>) {
    val n = line.length
    var start = 0
    var first = true
    while (start < n) {
        val c = line[start]
        if (c.isWhitespace()) {
            start++
            continue
        }
        val kind: LpTokenKind
        val end: Int
        if (c in '0'..'9' || (c == '.' && start + 1 < n && line[start + 1] in '0'..'9')) {
            kind = LpTokenKind.NUMBER
            end = scanUnsignedDecimalEnd(line, start)
        } else if (start + 1 < n && isDoubleSymbol(c, line[start + 1])) {
            kind = LpTokenKind.SYMBOL
            end = start + 2
        } else if (isLpSymbol(c)) {
            kind = LpTokenKind.SYMBOL
            end = start + 1
        } else {
            kind = LpTokenKind.NAME
            end = nameEnd(line, start)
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
            if (closing < 0 || !allSubscriptChars(line, end + 1, closing)) break
            end = closing + 1
        } else {
            if (isLpSymbol(line[end])) break
            end++
        }
    }
    return end
}

private fun allSubscriptChars(line: String, start: Int, end: Int): Boolean {
    for (i in start until end) {
        val c = line[i]
        if (!c.isLetterOrDigit() && c != '_' && c != '.' && c != ',' && c != '$') return false
    }
    return true
}
