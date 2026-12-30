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

                is OznItem.FunDecl -> Unit
            }
            items.add(item)
        }
        return items
    }

    private fun parseItem(): OznItem {
        val tk = peek()
        return when {
            tk.kind == OznTokenKind.KEYWORD && tk.text == "output" -> parseOutputItem()
            tk.kind == OznTokenKind.KEYWORD && tk.text == "function" -> parseFunDecl()
            else -> parseVarDecl()
        }
    }

    private fun parseOutputItem(): OznItem.Output {
        expectKeyword("output")
        val expr = parseExpr()
        return OznItem.Output(listOf(expr))
    }

    private fun parseFunDecl(): OznItem.FunDecl {
        expectKeyword("function")
        val returnType = parseType()
        expectPunct(":")
        val name = expectIdent()
        expectPunct("(")
        val params = ArrayList<OznParam>()
        if (!peekPunct(")")) {
            params.add(parseParam())
            while (acceptPunct(",")) {
                if (peekPunct(")")) break
                params.add(parseParam())
            }
        }
        expectPunct(")")
        skipAnnotations()
        val body = if (acceptPunct("=")) parseExpr() else null
        return OznItem.FunDecl(name, params, body, returnType)
    }

    private fun parseParam(): OznParam {
        val type = parseType()
        expectPunct(":")
        val name = expectIdent()
        skipAnnotations()
        return OznParam(name, type)
    }

    private fun parseVarDecl(): OznItem.VarDecl {
        val type = parseType()
        expectPunct(":")
        val name = expectIdent()
        skipAnnotations()
        val init = if (acceptPunct("=")) parseExpr() else null
        return OznItem.VarDecl(name, init, type)
    }

    private fun skipAnnotations() {
        while (peekPunct("::")) {
            val annotationLine = peek().line
            advance()
            expectIdent()
            if (acceptPunct("(")) {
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
    }

    // Returns the declared type for function overload dispatch and numeric coercion.
    private fun parseType(): OznType {
        var isOpt = false
        var isAny = false
        while (true) {
            when {
                acceptKeyword("var") || acceptKeyword("par") -> Unit
                acceptKeyword("opt") -> isOpt = true
                acceptKeyword("any") -> isAny = true
                else -> break
            }
        }
        val base: OznType = when {
            acceptKeyword("array") -> {
                expectPunct("[")
                val indices = parseExprs()
                expectPunct("]")
                expectKeyword("of")
                val polyName = (indices.singleOrNull() as? OznExpr.Ident)
                    ?.name
                    ?.takeIf { it.startsWith("$") && !it.startsWith("$$") }
                OznType.Array(
                    element = parseType(),
                    rank = if (polyName == null) indices.size else null,
                    rankVar = polyName,
                )
            }
            acceptKeyword("set") -> {
                expectKeyword("of")
                OznType.Set(parseType())
            }
            acceptKeyword("int") -> OznType.Int
            acceptKeyword("float") -> OznType.Float
            acceptKeyword("bool") -> OznType.Bool
            acceptKeyword("string") -> OznType.String
            else -> {
                val expr = parseExpr()
                when {
                    expr is OznExpr.Ident && expr.name.startsWith("$") -> OznType.TypeVar(expr.name, allowOpt = isAny)
                    isAny -> OznType.Any
                    else -> OznType.Domain(expr)
                }
            }
        }
        return if (isOpt) OznType.Opt(base) else base
    }

    private fun parseExpr(): OznExpr = parseLogical()

    private fun parseIf(): OznExpr {
        expectKeyword("if")
        val branches = arrayListOf(parseBranch())
        while (acceptKeyword("elseif")) branches.add(parseBranch())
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
            if (!acceptPunct(";") && !acceptPunct(",")) {
                throw OznParseException("expected `;`, `,` or `}` at line ${peek().line}")
            }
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
        if (peekPunct("->") || peekPunct("<-")) {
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
        return if (acceptPunct("..")) OznExpr.Range(left, parseAdditive()) else left
    }

    private fun parseUnary(): OznExpr {
        if (peekPunct("-") || peekPunct("+") || peekKeyword("not")) {
            val op = advance().text
            return OznExpr.Unary(op, parseUnary())
        }
        return parsePostfix()
    }

    private fun parsePostfix(): OznExpr {
        var atom = parseAtom()
        while (acceptPunct("[")) {
            val idx = parseExprs()
            expectPunct("]")
            atom = OznExpr.Subscript(atom, idx)
        }
        return atom
    }

    private fun parseAtom(): OznExpr {
        val t = peek()
        if (peekKeyword("if")) return parseIf()
        if (peekKeyword("let")) return parseLet()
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
                if (acceptPunct("(")) {
                    val args = if (peekPunct(")")) emptyList() else parseExprs()
                    expectPunct(")")
                    return OznExpr.Call(name, args)
                }
                OznExpr.Ident(name)
            }

            OznTokenKind.PUNCT -> when (t.text) {
                "<>" -> {
                    advance()
                    OznExpr.AbsentLit
                }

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
        if (acceptPunct("]")) return OznExpr.ArrayLit(emptyList())
        // Lower row-table `[| ... |]` syntax to `array2d(...)`.
        if (acceptPunct("|")) {
            val rows = ArrayList<List<OznExpr>>()
            while (true) {
                if (!peekPunct("|")) rows.add(parseExprs())
                val separated = acceptPunct("|")
                if (acceptPunct("]") || !separated) break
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
        if (acceptPunct("}")) return OznExpr.SetLit(emptyList())
        return parseElementsOrComprehension("}", isSet = true)
    }

    private fun parseElementsOrComprehension(close: String, isSet: Boolean): OznExpr {
        val tupleIndices = if (!isSet) tryParseTupleIndex() else null
        return if (tupleIndices != null) {
            parseIndexedRest(tupleIndices, parseExpr(), close)
        } else {
            val first = parseExpr()
            if (!isSet && acceptPunct(":")) {
                parseIndexedRest(listOf(first), parseExpr(), close)
            } else {
                val result = if (acceptPunct("|")) {
                    OznExpr.Comprehension(first, parseGenerators(), isSet)
                } else {
                    val elements = parseCommaSeparated(first) { parseExpr() }
                    if (isSet) OznExpr.SetLit(elements) else OznExpr.ArrayLit(elements)
                }
                expectPunct(close)
                result
            }
        }
    }

    private fun tryParseTupleIndex(): List<OznExpr>? {
        if (!peekPunct("(")) return null
        val save = pos
        advance()
        val parsed = if (peekPunct(")")) {
            null
        } else {
            try {
                parseExprs().takeIf { acceptPunct(")") && acceptPunct(":") }
            } catch (_: OznParseException) {
                null
            }
        }
        if (parsed == null) pos = save
        return parsed
    }

    private fun parseIndexedRest(firstIndices: List<OznExpr>, firstValue: OznExpr, close: String): OznExpr {
        val result = if (acceptPunct("|")) {
            OznExpr.Comprehension(firstValue, parseGenerators(), isSet = false, indices = firstIndices)
        } else {
            val entries = ArrayList<Pair<List<OznExpr>, OznExpr>>()
            entries.add(firstIndices to firstValue)
            while (acceptPunct(",")) {
                val idx = tryParseTupleIndex() ?: run {
                    val single = parseExpr()
                    expectPunct(":")
                    listOf(single)
                }
                entries.add(idx to parseExpr())
            }
            OznExpr.IndexedArrayLit(entries)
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
                val nxt = advance().text
                if (peekKeyword("in") || peekPunct(",")) {
                    names.add(nxt)
                    continue
                }
            }
            pos = save
            break
        }
        expectKeyword("in")
        val source = parseExpr()
        val where = if (acceptKeyword("where")) parseExpr() else null
        return OznExpr.Generator(names, source, where)
    }

    private fun parseExprs(): List<OznExpr> = parseCommaSeparated(parseExpr()) { parseExpr() }

    private fun <T> parseCommaSeparated(first: T, parseItem: () -> T): MutableList<T> {
        val list = ArrayList<T>()
        list.add(first)
        while (acceptPunct(",")) list.add(parseItem())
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

    private fun acceptKeyword(kw: String): Boolean = peekKeyword(kw).also { if (it) advance() }

    private fun acceptPunct(p: String): Boolean = peekPunct(p).also { if (it) advance() }

    private fun expectKeyword(kw: String) {
        if (!acceptKeyword(kw)) failExpected("keyword `$kw`")
    }

    private fun expectPunct(p: String) {
        if (!acceptPunct(p)) failExpected("`$p`")
    }

    private fun expectIdent(): String {
        if (peek().kind != OznTokenKind.IDENT) failExpected("identifier")
        return advance().text
    }

    private fun failExpected(expected: String): Nothing =
        throw OznParseException("expected $expected, got `${peek().text}` at line ${peek().line}")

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
