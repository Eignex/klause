package com.eignex.klause.formats.minizinc

import com.eignex.klause.formats.FormatException

internal class OznParser(private val tokens: List<OznToken>) {
    private var pos: Int = 0

    fun parse(): List<OznItem> {
        val items = ArrayList<OznItem>()
        val declaredNames = HashSet<String>()
        var sawOutput = false
        while (peek().kind != OznTokenKind.EOF) {
            val item = parseItem()
            expectPunct(";")
            when (item) {
                is OznItem.Output -> {
                    if (sawOutput) throw OznParseException("duplicate output item at line ${peek().line}")
                    sawOutput = true
                }

                is OznItem.VarDecl -> if (!declaredNames.add(item.name)) {
                    throw OznParseException("duplicate declaration of `${item.name}` at line ${peek().line}")
                }
            }
            items.add(item)
        }
        return items
    }

    private fun parseItem(): OznItem {
        val tk = peek()
        return when {
            tk.kind == OznTokenKind.KEYWORD && tk.text == "output" -> parseOutputItem()
            else -> parseVarDecl()
        }
    }

    private fun parseOutputItem(): OznItem.Output {
        expectKeyword("output")
        val expr = parseExpr()
        return OznItem.Output(listOf(expr))
    }

    private fun parseVarDecl(): OznItem.VarDecl {
        if (peekKeyword("var") || peekKeyword("par")) advance()
        parseType()
        expectPunct(":")
        val name = expectIdent()
        while (peekPunct("::")) {
            val annotationLine = peek().line
            advance()
            expectIdent()
            if (peekPunct("(")) {
                advance()
                var depth = 1
                while (depth > 0 && peek().kind != OznTokenKind.EOF) {
                    val t = advance()
                    if (t.kind == OznTokenKind.PUNCT) {
                        when (t.text) {
                            "(" -> depth++
                            ")" -> depth--
                        }
                    }
                }
                if (depth != 0) throw OznParseException("unterminated annotation at line $annotationLine")
            }
        }
        val init = if (peekPunct("=")) {
            advance()
            parseExpr()
        } else {
            null
        }
        return OznItem.VarDecl(name, init)
    }

    // Values come from initializers, so the declared type is consumed and discarded.
    private fun parseType() {
        if (peekKeyword("array")) {
            advance()
            expectPunct("[")
            parseCommaSeparated(parseExpr()) { parseExpr() }
            expectPunct("]")
            expectKeyword("of")
            parseType()
            return
        }
        if (peekKeyword("set")) {
            advance()
            expectKeyword("of")
            expectKeyword("int")
            return
        }
        if (peekKeyword("var")) advance() // tolerate `var int`
        when {
            peekKeyword("int") -> advance()
            peekKeyword("bool") -> advance()
            peekKeyword("float") -> advance()
            else -> parseExpr()
        }
    }

    private fun parseExpr(): OznExpr = parseLogical()

    private fun parseIf(): OznExpr {
        expectKeyword("if")
        val branches = arrayListOf(parseBranch())
        while (peekKeyword("elseif")) {
            advance()
            branches.add(parseBranch())
        }
        expectKeyword("else")
        val elseE = parseExpr()
        expectKeyword("endif")
        return OznExpr.If(branches, elseE)
    }

    private fun parseBranch(): Pair<OznExpr, OznExpr> {
        val condition = parseExpr()
        expectKeyword("then")
        return condition to parseExpr()
    }

    private fun parseLet(): OznExpr {
        expectKeyword("let")
        expectPunct("{")
        val decls = ArrayList<OznItem.VarDecl>()
        while (!peekPunct("}")) {
            decls.add(parseVarDecl())
            if (peekPunct("}")) break
            if (!peekPunct(";") && !peekPunct(",")) {
                throw OznParseException("expected `;`, `,` or `}` at line ${peek().line}")
            }
            advance()
        }
        expectPunct("}")
        expectKeyword("in")
        val body = parseExpr()
        return OznExpr.Let(decls, body)
    }

    // Boolean connectives, loosest to tightest: equivalence (`<->`), implication (`->`/`<-`),
    // disjunction (`\/`/`xor`), then conjunction (`/\`) — matching MiniZinc precedence.
    private fun parseLogical(): OznExpr = parseEquivalence()

    private fun parseEquivalence(): OznExpr =
        parseLeftAssociative({ parseImplication() }) { it.kind == OznTokenKind.PUNCT && it.text == "<->" }

    private fun parseImplication(): OznExpr {
        val left = parseDisjunction()
        if (peek().kind == OznTokenKind.PUNCT && (peek().text == "->" || peek().text == "<-")) {
            val op = advance().text
            return OznExpr.Binary(op, left, parseImplication())
        }
        return left
    }

    private inline fun parseLeftAssociative(operand: () -> OznExpr, isOperator: (OznToken) -> Boolean): OznExpr {
        var left = operand()
        while (isOperator(peek())) {
            val op = advance().text
            left = OznExpr.Binary(if (op == "==") "=" else op, left, operand())
        }
        return left
    }

    private fun parseDisjunction(): OznExpr = parseLeftAssociative({ parseConjunction() }) {
        (it.kind == OznTokenKind.PUNCT && it.text == "\\/") ||
            (it.kind == OznTokenKind.KEYWORD && it.text == "xor")
    }

    private fun parseConjunction(): OznExpr =
        parseLeftAssociative({ parseComparison() }) { it.kind == OznTokenKind.PUNCT && it.text == "/\\" }

    private fun parseComparison(): OznExpr = parseLeftAssociative({ parseSetRelation() }) {
        it.kind == OznTokenKind.PUNCT && it.text in setOf("<", "<=", ">", ">=", "=", "==", "!=")
    }

    private fun parseSetRelation(): OznExpr = parseLeftAssociative({ parseSetUnion() }) {
        it.kind == OznTokenKind.KEYWORD && it.text in setOf("in", "subset", "superset")
    }

    private fun parseSetUnion(): OznExpr = parseLeftAssociative({ parseSetIntersect() }) {
        it.kind == OznTokenKind.KEYWORD && it.text in setOf("union", "diff", "symdiff")
    }

    private fun parseSetIntersect(): OznExpr = parseLeftAssociative({ parseRange() }) {
        it.kind == OznTokenKind.KEYWORD && it.text == "intersect"
    }

    private fun parseAdditive(): OznExpr = parseLeftAssociative({ parseMultiplicative() }) {
        it.kind == OznTokenKind.PUNCT && it.text in setOf("+", "-", "++")
    }

    private fun parseMultiplicative(): OznExpr = parseLeftAssociative({ parseUnary() }) {
        val isPunct = it.kind == OznTokenKind.PUNCT && it.text in setOf("*", "/")
        isPunct || (it.kind == OznTokenKind.KEYWORD && it.text in setOf("div", "mod"))
    }

    // `..` binds looser than the arithmetic operators but tighter than comparison, so `1..n-1` is
    // `1..(n-1)` — the ubiquitous MiniZinc index-set idiom — not `(1..n)-1`.
    private fun parseRange(): OznExpr {
        val left = parseAdditive()
        if (peek().kind == OznTokenKind.PUNCT && peek().text == "..") {
            advance()
            val right = parseAdditive()
            return OznExpr.Range(left, right)
        }
        return left
    }

    private fun parseUnary(): OznExpr {
        val t = peek()
        if (t.kind == OznTokenKind.PUNCT && (t.text == "-" || t.text == "+")) {
            val op = advance().text
            val operand = parseUnary()
            return OznExpr.Unary(op, operand)
        }
        if (t.kind == OznTokenKind.KEYWORD && t.text == "not") {
            advance()
            val operand = parseUnary()
            return OznExpr.Unary("not", operand)
        }
        return parsePostfix()
    }

    private fun parsePostfix(): OznExpr {
        var atom = parseAtom()
        while (peek().kind == OznTokenKind.PUNCT && peek().text == "[") {
            advance()
            val idx = parseCommaSeparated(parseExpr()) { parseExpr() }
            expectPunct("]")
            atom = OznExpr.Subscript(atom, idx)
        }
        return atom
    }

    private fun parseAtom(): OznExpr {
        val t = peek()
        if (t.kind == OznTokenKind.KEYWORD && t.text == "if") return parseIf()
        if (t.kind == OznTokenKind.KEYWORD && t.text == "let") return parseLet()
        return when (t.kind) {
            OznTokenKind.INT -> {
                advance()
                OznExpr.IntLit(parseLongLiteral(t))
            }

            OznTokenKind.FLOAT -> {
                advance()
                OznExpr.FloatLit(parseDoubleLiteral(t))
            }

            OznTokenKind.BOOL -> {
                advance()
                OznExpr.BoolLit(t.text == "true")
            }

            OznTokenKind.STRING -> {
                advance()
                OznExpr.StringLit(t.text)
            }

            OznTokenKind.IDENT, OznTokenKind.KEYWORD -> {
                val name = advance().text
                if (peekPunct("(")) {
                    advance()
                    val args = if (peekPunct(")")) emptyList() else parseExprList(stopPunct = ")")
                    expectPunct(")")
                    return OznExpr.Call(name, args)
                }
                OznExpr.Ident(name)
            }

            OznTokenKind.PUNCT -> when (t.text) {
                "(" -> {
                    advance()
                    val e = parseExpr()
                    expectPunct(")")
                    e
                }

                "[" -> parseArrayOrComprehension()

                "{" -> parseSetOrComprehension()

                else -> throw OznParseException("unexpected token `${t.text}` at line ${t.line}")
            }

            OznTokenKind.EOF -> throw OznParseException("unexpected EOF")
        }
    }

    private fun parseArrayOrComprehension(): OznExpr {
        expectPunct("[")
        if (peekPunct("]")) {
            advance()
            return OznExpr.ArrayLit(emptyList())
        }
        // Lower row-table `[| ... |]` syntax to `array2d(...)`.
        if (peekPunct("|")) {
            advance()
            val rows = ArrayList<List<OznExpr>>()
            while (true) {
                if (!peekPunct("|")) rows.add(parseCommaSeparated(parseExpr()) { parseExpr() })
                if (peekPunct("|")) {
                    advance()
                    if (peekPunct("]")) {
                        advance()
                        break
                    }
                } else if (peekPunct("]")) {
                    advance()
                    break
                } else {
                    break
                }
            }
            val n = rows.size
            val m = rows.firstOrNull()?.size ?: 0
            val flat = rows.flatten()
            return OznExpr.Call(
                "array2d",
                listOf(
                    OznExpr.Range(OznExpr.IntLit(1), OznExpr.IntLit(n.toLong())),
                    OznExpr.Range(OznExpr.IntLit(1), OznExpr.IntLit(m.toLong())),
                    OznExpr.ArrayLit(flat),
                ),
            )
        }
        return parseElementsOrComprehension("]", isSet = false)
    }

    private fun parseSetOrComprehension(): OznExpr {
        expectPunct("{")
        if (peekPunct("}")) {
            advance()
            return OznExpr.SetLit(emptyList())
        }
        return parseElementsOrComprehension("}", isSet = true)
    }

    private fun parseElementsOrComprehension(close: String, isSet: Boolean): OznExpr {
        val first = parseExpr()
        val result = if (peekPunct("|")) {
            advance()
            OznExpr.Comprehension(first, parseGenerators(), isSet)
        } else {
            val elements = parseCommaSeparated(first) { parseExpr() }
            if (isSet) OznExpr.SetLit(elements) else OznExpr.ArrayLit(elements)
        }
        expectPunct(close)
        return result
    }

    private fun parseGenerators(): List<OznExpr.Generator> = parseCommaSeparated(parseGenerator()) { parseGenerator() }

    private fun parseGenerator(): OznExpr.Generator {
        val names = ArrayList<String>()
        names.add(expectIdent())
        while (peekPunct(",")) {
            // Disambiguate `i, j in ...` (same generator) from `i in ..., j in ...`.
            val save = pos
            advance()
            if (peek().kind == OznTokenKind.IDENT) {
                val nxt = peek().text
                advance()
                if (peekKeyword("in") || peekPunct(",")) {
                    names.add(nxt)
                    continue
                } else {
                    pos = save
                    break
                }
            } else {
                pos = save
                break
            }
        }
        expectKeyword("in")
        val source = parseExpr()
        val where: OznExpr? = if (peekKeyword("where")) {
            advance()
            parseExpr()
        } else {
            null
        }
        return OznExpr.Generator(names, source, where)
    }

    private fun parseExprList(stopPunct: String): List<OznExpr> {
        if (peek().kind == OznTokenKind.PUNCT && peek().text == stopPunct) return emptyList()
        return parseCommaSeparated(parseExpr()) { parseExpr() }
    }

    private fun <T> parseCommaSeparated(first: T, parseItem: () -> T): MutableList<T> {
        val list = ArrayList<T>()
        list.add(first)
        while (peekPunct(",")) {
            advance()
            list.add(parseItem())
        }
        return list
    }

    private fun peek(): OznToken = tokens[pos]
    private fun advance(): OznToken = tokens[pos++]

    private fun peekKeyword(kw: String): Boolean {
        val t = peek()
        return t.kind == OznTokenKind.KEYWORD && t.text == kw
    }

    private fun peekPunct(p: String): Boolean {
        val t = peek()
        return t.kind == OznTokenKind.PUNCT && t.text == p
    }

    private fun expectKeyword(kw: String) {
        val t = peek()
        if (t.kind != OznTokenKind.KEYWORD || t.text != kw) {
            throw OznParseException("expected keyword `$kw`, got `${t.text}` at line ${t.line}")
        }
        advance()
    }

    private fun expectPunct(p: String) {
        val t = peek()
        if (t.kind != OznTokenKind.PUNCT || t.text != p) {
            throw OznParseException("expected `$p`, got `${t.text}` at line ${t.line}")
        }
        advance()
    }

    private fun expectIdent(): String {
        val t = peek()
        if (t.kind != OznTokenKind.IDENT) {
            throw OznParseException("expected identifier, got `${t.text}` at line ${t.line}")
        }
        return advance().text
    }

    private fun parseLongLiteral(t: OznToken): Long = t.text.toLongOrNull()
        ?: throw OznParseException("integer literal `${t.text}` out of 64-bit range at line ${t.line}")

    private fun parseDoubleLiteral(t: OznToken): Double {
        val value = t.text.toDoubleOrNull()
            ?: throw OznParseException("float literal `${t.text}` is malformed at line ${t.line}")
        if (!value.isFinite()) {
            throw OznParseException("float literal `${t.text}` is outside the finite range at line ${t.line}")
        }
        return value
    }
}

/** Raised when parsing or evaluating MiniZinc `.ozn` output fails. */
class OznParseException : FormatException {
    constructor(message: String) : super("MiniZinc output", message)

    internal constructor(message: String, cause: Throwable) : super("MiniZinc output", message, cause)
}
