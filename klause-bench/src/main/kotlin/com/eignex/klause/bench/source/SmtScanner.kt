package com.eignex.klause.bench.source

// Scan streamed commands and responses without building S-expressions. Offsets count UTF-16 units.
// A quoted item occupies one argument but cannot be a command, response or numeral.
internal abstract class SmtScanner {
    var depth = 0
        private set
    protected var offset = 0L
        private set
    private var comment = false
    private var quote = ' '
    private var closingString = false
    private var limit = -1
    private val token = StringBuilder()

    val atTopLevel: Boolean get() = depth == 0 && quote == ' ' && !comment && limit < 0

    // List events see the depth before the parenthesis. A zero limit skips the token entirely.
    protected abstract fun openList()
    protected abstract fun closeList()
    protected abstract fun atom(text: String)
    protected abstract fun tokenLimit(first: Char): Int

    // Keep one character past the longest relevant command to distinguish its extensions.
    protected val commandLimit: Int get() = "check-sat-assuming".length + 1

    fun feed(text: CharSequence) {
        for (char in text) feed(char)
    }

    fun feed(char: Char) {
        consume(char)
        offset++
    }

    fun finish() {
        if (limit > 0) atom(token.toString())
        limit = -1
    }

    private fun consume(char: Char) {
        if (comment) {
            if (char == '\n' || char == '\r') comment = false
            return
        }
        if (closingString) {
            closingString = false
            if (char == '"') return
            quote = ' '
        }
        if (quote != ' ') {
            if (char == quote) {
                if (char == '"') closingString = true else quote = ' '
            }
            return
        }
        if (limit >= 0 && (char.isWhitespace() || char in "();|\"")) finish()
        when {
            char.isWhitespace() -> Unit
            char == ';' -> comment = true
            char == '|' || char == '"' -> {
                atom("")
                quote = char
            }
            char == '(' -> {
                openList()
                depth++
            }
            char == ')' -> {
                closeList()
                if (depth > 0) depth--
            }
            else -> {
                if (limit < 0) {
                    limit = tokenLimit(char)
                    token.setLength(0)
                }
                if (token.length < limit) token.append(char)
            }
        }
    }
}
