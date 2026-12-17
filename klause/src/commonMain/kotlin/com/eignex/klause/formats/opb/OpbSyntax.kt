package com.eignex.klause.formats.opb

import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.io.CharSource
import com.eignex.util.io.lineSequence
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt

// Only validates and represents the input; OpbDecoder lowers it.
internal object OpbSyntax {

    fun parse(source: CharSource): OpbDocument {
        val statements = ArrayList<OpbStatement>()
        val numDeclaredVars = read(source) { statement ->
            statements += when (statement) {
                is OpbStatement.Objective -> statement.copy(terms = statement.terms.toList())
                is OpbStatement.Constraint -> statement.copy(
                    relation = statement.relation.copy(terms = statement.relation.terms.toList()),
                )
                is OpbStatement.SoftHeader -> statement
            }
        }
        return OpbDocument(numDeclaredVars, statements)
    }

    data class SourceHeader(val numDeclaredVars: Int, val softTop: Long?)

    fun sourceHeader(source: CharSource): SourceHeader {
        var maxVariableIndex = 0
        var firstInStatement = true
        var readTop = false
        var softTop: Long? = null
        scan(source) { line, from, to ->
            when {
                line[from] == ';' -> {
                    firstInStatement = true
                    readTop = false
                }
                firstInStatement -> {
                    firstInStatement = false
                    readTop = to - from == 5 && line.regionMatches(from, "soft:", 0, 5)
                    if (readTop) softTop = null
                }
                readTop -> {
                    softTop = parseLongOrNull(from, to) { line[it] }
                    readTop = false
                }
            }
            val prefix = if (line[from] == '~') from + 1 else from
            if (prefix < to && line[prefix] == 'x') {
                val index = parseLongOrNull(prefix + 1, to) { line[it] }
                if (index != null && index in 1..Int.MAX_VALUE.toLong()) {
                    maxVariableIndex = maxOf(maxVariableIndex, index.toInt())
                }
            }
        }
        return SourceHeader(maxVariableIndex, softTop)
    }

    fun read(source: CharSource, variableCount: Int? = null, onStatement: (OpbStatement) -> Unit): Int {
        val tokens = StatementTokens()
        var firstToken = 0L
        var numDeclaredVars = 0
        scan(source) { line, from, to ->
            if (line[from] == ';') {
                if (tokens.size != 0) {
                    val statement = parseStatement(tokens)
                    numDeclaredVars = maxOf(numDeclaredVars, tokens.maxVariableIndex)
                    opbRequire(variableCount == null || numDeclaredVars <= variableCount) {
                        "OPB variable range changed between input passes"
                    }
                    onStatement(statement)
                }
                firstToken += tokens.size.toLong() + 1
                tokens.clear()
            } else {
                tokens.add(line, from, to)
            }
        }
        opbRequire(tokens.size == 0) { "OPB statement missing ';' terminator near token index $firstToken" }
        opbRequire(variableCount == null || numDeclaredVars == variableCount) {
            "OPB variable range changed between input passes"
        }
        return numDeclaredVars
    }

    private inline fun scan(source: CharSource, token: (String, Int, Int) -> Unit) {
        for (line in source.lineSequence()) {
            var i = 0
            while (i < line.length && line[i].isWhitespace()) i++
            if (i == line.length || line[i] == '*') continue
            while (i < line.length) {
                if (line[i].isWhitespace()) {
                    i++
                    continue
                }
                val start = i++
                if (line[start] != ';') {
                    while (i < line.length && !line[i].isWhitespace() && line[i] != ';') i++
                }
                token(line, start, i)
            }
        }
    }

    private fun parseStatement(tokens: StatementTokens): OpbStatement = when {
        tokens.matches(0, "min:") -> OpbStatement.Objective(parseTerms(tokens, 1, tokens.size))
        tokens.matches(0, "soft:") -> {
            val top = if (tokens.size > 1) parseLongIn(tokens, tokens.startOf(1), tokens.endOf(1), "soft top") else null
            opbRequire(tokens.size <= 2) { "OPB soft header has unexpected tokens: ${tokens.join(0, tokens.size)}" }
            OpbStatement.SoftHeader(top)
        }
        else -> {
            val softCost = parseSoftCost(tokens, 0)
            val bodyFrom = if (softCost != null) 1 else 0
            OpbStatement.Constraint(softCost, parseRelation(tokens, bodyFrom, tokens.size))
        }
    }

    private fun parseRelation(tokens: StatementTokens, from: Int, to: Int): OpbRelation {
        var opIdx = -1
        for (t in from until to) {
            if (tokens.matches(t, ">=") || tokens.matches(t, "<=") || tokens.matches(t, "=")) {
                opIdx = t
                break
            }
        }
        if (opIdx < 0) opbError("OPB constraint missing relational operator: ${tokens.join(from, to)}")
        opbRequire(opIdx + 1 < to) { "OPB constraint missing right-hand side: ${tokens.join(from, to)}" }
        opbRequire(opIdx + 2 == to) { "OPB constraint has tokens after its right-hand side: ${tokens.join(from, to)}" }
        val op = when {
            tokens.matches(opIdx, ">=") -> PbOp.GE
            tokens.matches(opIdx, "<=") -> PbOp.LE
            else -> PbOp.EQ
        }
        return OpbRelation(parseTerms(tokens, from, opIdx), op, parseBigInteger(tokens, opIdx + 1, "constraint rhs"))
    }

    private fun parseTerms(tokens: StatementTokens, from: Int, to: Int): List<OpbTerm> {
        val coefficients = LongArrayList()
        val singleLiterals = IntArrayList()
        var wideCoefficients: MutableMap<Int, BigInt>? = null
        var products: MutableMap<Int, IntArray>? = null
        var idx = from
        while (idx < to) {
            val term = coefficients.size
            val coefficient = tokens.longOrNull(tokens.startOf(idx), tokens.endOf(idx))
            if (coefficient == null) {
                val wide = parseWideInteger(tokens, idx, "coefficient")
                val wideTerms = wideCoefficients ?: HashMap<Int, BigInt>().also { wideCoefficients = it }
                wideTerms[term] = wide
            }
            coefficients.add(coefficient ?: 0L)
            idx++
            opbRequire(idx < to && isVarToken(tokens, idx)) {
                "OPB term missing variable after coefficient '${coefficient ?: wideCoefficients?.get(term)}'"
            }
            val first = parseLit(tokens, idx++)
            singleLiterals.add(first)
            if (idx < to && isVarToken(tokens, idx)) {
                val literals = IntArrayList()
                literals.add(first)
                do {
                    literals.add(parseLit(tokens, idx++))
                } while (idx < to && isVarToken(tokens, idx))
                val productTerms = products ?: HashMap<Int, IntArray>().also { products = it }
                productTerms[term] = literals.toIntArray()
            }
        }
        return OpbTerms(coefficients.toLongArray(), singleLiterals.toIntArray(), wideCoefficients, products)
    }

    private fun parseSoftCost(tokens: StatementTokens, t: Int): Long? {
        val start = tokens.startOf(t)
        val end = tokens.endOf(t)
        if (end - start < 2 || tokens.charAt(start) != '[' || tokens.charAt(end - 1) != ']') return null
        return parseLongIn(tokens, start + 1, end - 1, "soft cost").also {
            opbRequire(it >= 0) { "OPB soft cost must be non-negative: $it" }
        }
    }

    private fun parseLongIn(tokens: StatementTokens, from: Int, to: Int, role: String): Long =
        tokens.longOrNull(from, to) ?: if (tokens.isIntegerText(from, to)) {
            opbError("OPB $role exceeds the supported 64-bit range: '${tokens.slice(from, to)}'")
        } else {
            opbError("OPB $role not an integer: '${tokens.slice(from, to)}'")
        }

    private fun parseBigInteger(tokens: StatementTokens, t: Int, role: String): BigInt =
        tokens.longOrNull(tokens.startOf(t), tokens.endOf(t))?.let { bigIntOf(it) } ?: parseWideInteger(tokens, t, role)

    private fun parseWideInteger(tokens: StatementTokens, t: Int, role: String): BigInt {
        val from = tokens.startOf(t)
        val to = tokens.endOf(t)
        opbRequire(tokens.isIntegerText(from, to)) { "OPB $role not an integer: '${tokens.slice(from, to)}'" }
        return parseBigInt(tokens.slice(from, to).removePrefix("+"))
    }

    private fun isVarToken(tokens: StatementTokens, t: Int): Boolean {
        val c = tokens.charAt(tokens.startOf(t))
        return c == 'x' || c == '~'
    }

    private fun parseLit(tokens: StatementTokens, t: Int): Int {
        var p = tokens.startOf(t)
        val end = tokens.endOf(t)
        val negated = tokens.charAt(p) == '~'
        if (negated) p++
        opbRequire(p < end && tokens.charAt(p) == 'x') { "OPB variable must start with 'x', got '${tokens.token(t)}'" }
        val index = tokens.intOrNull(p + 1, end)
            ?: opbError("OPB variable index not parseable: '${tokens.token(t)}'")
        val v = index - 1
        opbRequire(v >= 0) { "OPB variable index out of range: '${tokens.token(t)}'" }
        tokens.maxVariableIndex = maxOf(tokens.maxVariableIndex, index)
        return Lit.make(v, positive = !negated)
    }
}

private fun opbError(msg: String): Nothing = throw OpbFormatException(msg)

private inline fun opbRequire(condition: Boolean, msg: () -> String) {
    if (!condition) throw OpbFormatException(msg())
}

private class StatementTokens {
    private var chars = CharArray(INITIAL_CHARS)
    private var charCount = 0
    private var starts = IntArray(INITIAL_TOKENS)
    private var ends = IntArray(INITIAL_TOKENS)

    var size: Int = 0
        private set
    var maxVariableIndex: Int = 0

    fun clear() {
        size = 0
        charCount = 0
        maxVariableIndex = 0
    }

    fun startOf(t: Int): Int = starts[t]
    fun endOf(t: Int): Int = ends[t]
    fun charAt(i: Int): Char = chars[i]

    fun add(line: String, from: Int, to: Int) {
        if (size == starts.size) {
            starts = starts.copyOf(size * 2)
            ends = ends.copyOf(size * 2)
        }
        val len = to - from
        if (charCount + len > chars.size) {
            var cap = chars.size * 2
            while (cap < charCount + len) cap *= 2
            chars = chars.copyOf(cap)
        }
        starts[size] = charCount
        for (k in 0 until len) chars[charCount + k] = line[from + k]
        charCount += len
        ends[size] = charCount
        size++
    }

    fun slice(from: Int, to: Int): String = chars.concatToString(from, to)
    fun token(t: Int): String = slice(starts[t], ends[t])

    fun join(from: Int, to: Int): String = buildString {
        for (t in from until to) {
            if (t > from) append(' ')
            appendRange(chars, starts[t], ends[t])
        }
    }

    fun matches(t: Int, text: String): Boolean {
        val start = starts[t]
        if (ends[t] - start != text.length) return false
        for (k in text.indices) if (chars[start + k] != text[k]) return false
        return true
    }

    fun isIntegerText(from: Int, to: Int): Boolean {
        var p = from
        if (p < to && (chars[p] == '+' || chars[p] == '-')) p++
        if (p >= to) return false
        while (p < to) {
            if (chars[p] !in '0'..'9') return false
            p++
        }
        return true
    }

    fun longOrNull(from: Int, to: Int): Long? = parseLongOrNull(from, to) { chars[it] }

    fun intOrNull(from: Int, to: Int): Int? {
        val v = longOrNull(from, to) ?: return null
        return if (v in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) v.toInt() else null
    }

    private companion object {
        const val INITIAL_CHARS = 1 shl 12
        const val INITIAL_TOKENS = 1 shl 10
    }
}

private inline fun parseLongOrNull(from: Int, to: Int, charAt: (Int) -> Char): Long? {
    var p = from
    if (p >= to) return null
    val negative = charAt(p) == '-'
    if (negative || charAt(p) == '+') p++
    if (p >= to) return null
    var acc = 0L
    while (p < to) {
        val c = charAt(p++)
        if (c !in '0'..'9') return null
        val digit = c - '0'
        if (acc < Long.MIN_VALUE / 10) return null
        acc *= 10
        if (acc < Long.MIN_VALUE + digit) return null
        acc -= digit
    }
    if (negative) return acc
    return if (acc == Long.MIN_VALUE) null else -acc
}
