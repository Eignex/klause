package com.eignex.klause.formats.minizinc

import com.eignex.klause.formats.ZincLexer
import com.eignex.util.io.CharReader
import com.eignex.util.io.StringCharSource

internal class OznLexer(source: String) : ZincLexer(CharReader(StringCharSource(source)), outputModel = true) {
    fun tokenize(): List<OznToken> {
        val out = ArrayList<OznToken>()
        while (true) {
            skipSpace()
            if (reader.eof()) break
            if (peek() == '/' && peek(1) == '*') skipBlockComment() else out.add(nextToken())
        }
        out.add(OznToken(OznTokenKind.EOF, "", line))
        return out
    }

    private fun skipBlockComment() {
        val start = line
        take()
        take()
        while (!reader.eof()) {
            if (take() == '*' && peek() == '/') {
                take()
                return
            }
        }
        throw OznParseException("unterminated block comment at line $start")
    }

    private fun nextToken(): OznToken {
        val start = line
        val c = peek()
        return when {
            c == '"' || c == '\'' -> {
                val kind = if (c == '"') OznTokenKind.STRING else OznTokenKind.IDENT
                val value = quoted() ?: run {
                    val what = if (c == '"') "string literal" else "quoted identifier"
                    throw OznParseException("unterminated $what at line $start")
                }
                OznToken(kind, value, start)
            }
            c.isDigit() -> {
                text.clear()
                val kind = if (decimal()) OznTokenKind.FLOAT else OznTokenKind.INT
                OznToken(kind, text.toString(), start)
            }
            c == '$' || c.isLetter() || c == '_' -> {
                text.clear()
                while (peek() == '$') text.append(take())
                if (!peek().isLetter() && peek() != '_') unexpected(c)
                val name = word()
                OznToken(kind(name), name, start)
            }
            else -> OznToken(OznTokenKind.PUNCT, punct(c), start)
        }
    }

    private fun kind(text: String): OznTokenKind = when (text) {
        "true", "false" -> OznTokenKind.BOOL

        "output", "function", "array", "set", "of", "var", "par", "opt", "any",
        "int", "bool", "float", "string",
        "if", "then", "elseif", "else", "endif", "in", "where", "let", "not", "xor",
        "union", "diff", "symdiff", "intersect", "subset", "superset",
        "div", "mod",
        "show", "show2d", "show3d", "show_int", "show_float", "fix",
        "array1d", "array2d", "array3d", "array4d", "array5d", "array6d",
        "min", "max", "abs", "sum", "product",
        "bool2int", "int2float",
        ->
            OznTokenKind.KEYWORD

        else -> OznTokenKind.IDENT
    }

    private fun unexpected(c: Char): Nothing = throw OznParseException("unexpected character `$c` at line $line")

    private fun punct(c: Char): String {
        if (c == '<' && peek(1) == '-' && peek(2) == '>') {
            repeat(3) { take() }
            return "<->"
        }
        when (val pair = "$c${peek(1)}") {
            "..", "==", "!=", "<=", ">=", "->", "<-", "++", "/\\", "\\/", "::", "<>" -> {
                take()
                take()
                return pair
            }
        }
        if (c !in SINGLE_PUNCT) unexpected(c)
        return take().toString()
    }
}

// Two-character operators are matched before this fallthrough; anything else is rejected.
private val SINGLE_PUNCT: Set<Char> = "()[]{},:;=+-*/<>!.|".toSet()

internal enum class OznTokenKind {
    IDENT,
    KEYWORD,
    INT,
    FLOAT,
    STRING,
    BOOL,
    PUNCT,
    EOF,
}

internal data class OznToken(val kind: OznTokenKind, val text: String, val line: Int)
