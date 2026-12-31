package com.eignex.klause.formats.flatzinc

import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BigFraction

// Recursive-descent FlatZinc 1.6 parser with one-token lookahead.
internal class FlatZincParser(private val lexer: FlatZincLexer) {
    private var lookahead: FznToken? = null

    fun parse(): FznModel {
        while (true) {
            val kw = peekKeyword()
            if (kw == "predicate" || kw == "annotation") skipUntilSemicolon() else break
        }
        val decls = ArrayList<FznVarDecl>()
        while (isStartOfVarDecl()) {
            decls.add(parseVarDecl())
        }
        val constraints = ArrayList<FznConstraint>()
        while (peekKeyword() == "constraint") constraints.add(parseConstraint())
        val solve = parseSolve()
        val output = if (peekKeyword() == "output") parseOutput() else null
        if (peek() !is FznToken.Eof) failHere("expected end of input after solve item")
        return FznModel(decls, constraints, solve, output)
    }

    private fun isStartOfVarDecl(): Boolean = when (peekKeyword()) {
        "var", "par", "array", "bool", "int", "float", "set" -> true
        else -> false
    }

    private fun parseVarDecl(): FznVarDecl {
        val startLine = peek().line
        val startCol = peek().col
        val isVar = matchKw("var")
        if (!isVar) matchKw("par")
        val type: FznType = parseType()
        expect(":", "expected `:` in variable declaration")
        val name = expectIdent()
        val anns = parseAnnotations()
        val value = if (matchPunct("=")) parseExpr() else null
        expect(";", "expected `;` ending declaration")
        val isVarFinal = isVar || (type is FznType.Array && type.elementIsVar)
        return FznVarDecl(name, type, isVarFinal, anns, value, startLine, startCol)
    }

    private fun parseType(): FznType {
        if (matchKw("array")) {
            expect("[", "expected `[` after `array`")
            val lo = expectIntLit()
            expect("..", "expected `..` in array index range")
            val hi = expectIntLit()
            if (lo != 1L) failHere("FlatZinc arrays must use a 1-based index range, got [$lo..$hi]")
            if (hi !in 0..Int.MAX_VALUE.toLong()) {
                failHere("FlatZinc array length out of range: [$lo..$hi]")
            }
            expect("]", "expected `]` closing index range")
            expectKw("of")
            val elementIsVar = matchKw("var")
            val element = parseScalarType()
            return FznType.Array(hi.toInt(), element, elementIsVar)
        }
        return parseScalarType()
    }

    private fun parseScalarType(): FznType = when (val token = advance()) {
        is FznToken.Kw -> when (token.keyword) {
            "bool" -> FznType.Bool
            "int" -> FznType.IntAny
            "float" -> FznType.FloatAny
            "set" -> {
                expectKw("of")
                FznType.SetOfInt(parseScalarType())
            }
            else -> token.fail("unexpected type keyword '${token.keyword}'")
        }
        is FznToken.IntLit -> {
            expect("..", "expected `..` in int range")
            FznType.IntRange(token.value, expectIntLit())
        }
        is FznToken.FloatLit -> {
            expect("..", "expected `..` in float range")
            val hi = expectFloatOrIntAsDouble()
            if (token.value > hi) failHere("empty float range ${token.value}..$hi is not supported")
            FznType.FloatRange(token.value, hi)
        }
        is FznToken.Punct if token.symbol == "{" -> FznType.IntSet(parseIntsUntilBrace("expected `}` closing int set"))
        else -> token.fail("expected a type")
    }

    private fun parseAnnotations(): List<FznAnnotation> {
        val out = ArrayList<FznAnnotation>()
        while (matchPunct("::")) out.add(parseAnnotation())
        return out
    }

    private fun parseAnnotation(): FznAnnotation {
        val name = expectIdent()
        if (!matchPunct("(")) return FznAnnotation(name, emptyList())
        return FznAnnotation(name, parseExprsUntil(")", "expected `)` closing annotation args"))
    }

    private fun parseConstraint(): FznConstraint {
        val startLine = peek().line
        val startCol = peek().col
        expectKw("constraint")
        val name = expectIdent()
        expect("(", "expected `(` after constraint name")
        val args = parseExprsUntil(")", "expected `)` closing constraint args")
        val anns = parseAnnotations()
        expect(";", "expected `;` after constraint")
        return FznConstraint(name, args, anns, startLine, startCol)
    }

    private fun parseSolve(): FznSolve {
        expectKw("solve")
        val anns = parseAnnotations()
        val tok = advance()
        if (tok !is FznToken.Kw) tok.fail("expected `satisfy` / `minimize` / `maximize`")
        val solve = when (tok.keyword) {
            "satisfy" -> FznSolve.Satisfy(anns)
            "minimize" -> FznSolve.Minimize(anns, parseExpr())
            "maximize" -> FznSolve.Maximize(anns, parseExpr())
            else -> tok.fail("unexpected solve goal '${tok.keyword}'")
        }
        expect(";", "expected `;`")
        return solve
    }

    private fun parseOutput(): List<FznExpr> {
        expectKw("output")
        expect("[", "expected `[` after output")
        val items = parseExprsUntil("]", "expected `]` closing output")
        expect(";", "expected `;` after output")
        return items
    }

    private fun parseExpr(): FznExpr = when (val tok = advance()) {
        is FznToken.Kw -> when (tok.keyword) {
            "true", "false" -> FznExpr.BoolLit(tok.keyword == "true")
            else -> tok.fail("unexpected keyword '${tok.keyword}' in expression")
        }
        is FznToken.IntLit -> if (matchPunct("..")) {
            FznExpr.IntRangeLit(tok.value, expectIntLit())
        } else {
            FznExpr.IntLit(tok.value)
        }
        is FznToken.FloatLit -> FznExpr.FloatLit(tok.value)
        is FznToken.StringLit -> FznExpr.StringLit(tok.value)
        is FznToken.Ident -> {
            val name = tok.name
            if (matchPunct("[")) {
                val idx = expectIntLit()
                expect("]", "expected `]` closing array access")
                if (idx !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) {
                    failHere("array index $idx is outside the supported integer range")
                }
                FznExpr.ArrayAccess(name, idx.toInt())
            } else if (matchPunct("(")) {
                FznExpr.AnnCall(name, parseExprsUntil(")", "expected `)` closing call"))
            } else {
                FznExpr.Ident(name)
            }
        }

        is FznToken.Punct -> when (tok.symbol) {
            "[" -> FznExpr.ArrayLit(parseExprsUntil("]", "expected `]` closing array literal"))
            "{" -> FznExpr.IntSetLit(parseIntsUntilBrace("expected `}` closing set literal"))
            else -> tok.fail("unexpected '${tok.symbol}' in expression")
        }
        is FznToken.Eof -> tok.fail("unexpected end of file in expression")
    }

    private fun parseExprsUntil(close: String, why: String): List<FznExpr> {
        val items = ArrayList<FznExpr>()
        parseItemsUntil(close, why) { items.add(parseExpr()) }
        return items
    }

    private fun parseIntsUntilBrace(why: String): LongArray {
        val values = LongArrayList()
        parseItemsUntil("}", why) { values.add(expectIntLit()) }
        return values.toLongArray()
    }

    private inline fun parseItemsUntil(close: String, why: String, item: () -> Unit) {
        if ((peek() as? FznToken.Punct)?.symbol != close) {
            item()
            while (matchPunct(",")) item()
        }
        expect(close, why)
    }

    private fun peek(): FznToken = lookahead ?: lexer.next().also { lookahead = it }
    private fun advance(): FznToken = peek().also { lookahead = null }

    private fun peekKeyword(): String? = (peek() as? FznToken.Kw)?.keyword

    private fun matchKw(kw: String): Boolean = (peekKeyword() == kw).also { if (it) advance() }
    private fun matchPunct(s: String): Boolean =
        ((peek() as? FznToken.Punct)?.symbol == s).also { if (it) advance() }
    private fun expectKw(kw: String) {
        if (!matchKw(kw)) failHere("expected keyword `$kw`")
    }
    private fun expect(symbol: String, why: String) {
        if (!matchPunct(symbol)) failHere(why)
    }
    private fun expectIdent(): String {
        val t = advance()
        return (t as? FznToken.Ident)?.name ?: t.fail("expected identifier")
    }

    private fun expectIntLit(): Long = when (val t = advance()) {
        is FznToken.IntLit -> t.value
        else -> t.fail("expected int literal")
    }

    private fun expectFloatOrIntAsDouble(): Double = when (val t = advance()) {
        is FznToken.FloatLit -> t.value
        is FznToken.IntLit -> BigFraction.ofLong(t.value).toDoubleExactOrNull() ?: throw UnsupportedFlatZincException(
            "Integer literal in float range is not exactly representable in binary64",
            t.line,
            t.col,
        )
        else -> t.fail("expected float literal")
    }

    private fun failHere(msg: String): Nothing = peek().fail(msg)

    private fun FznToken.fail(msg: String): Nothing = throw FlatZincParseException(msg, line, col)

    private fun skipUntilSemicolon() {
        while (peek() !is FznToken.Eof) {
            val t = advance()
            if (t is FznToken.Punct && t.symbol == ";") return
        }
        failHere("expected `;` ending declaration")
    }
}
