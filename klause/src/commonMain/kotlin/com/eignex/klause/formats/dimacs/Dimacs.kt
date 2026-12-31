package com.eignex.klause.formats.dimacs

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.scanLong
import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.collections.IntArrayList
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.forEachLine

/** Raised when a DIMACS CNF/WCNF document is malformed, so a caller can catch it via [FormatException]
 *  like the other input formats. */
class DimacsFormatException(msg: String) : FormatException("DIMACS", msg)

private fun dimacsError(msg: String): Nothing = throw DimacsFormatException(msg)

private inline fun dimacsRequire(cond: Boolean, msg: () -> String) {
    if (!cond) throw DimacsFormatException(msg())
}

// Parse a 32-bit `role` count, distinguishing a value that exceeds the range from a non-integer.
private fun dimacsInt(token: String, role: String): Int = token.toIntOrNull() ?: dimacsError(
    if (token.toLongOrNull() != null) {
        "DIMACS $role exceeds the 32-bit integer range: '$token'"
    } else {
        "DIMACS $role is not an integer: '$token'"
    },
)

/** DIMACS CNF/WCNF parser. */
object Dimacs {

    // Hard-clause sentinel when `top` is absent in `.wcnf`.
    private const val HARD_WEIGHT_SENTINEL: Long = Long.MAX_VALUE

    private class Header(val variables: Int, val clauses: Int, val top: Long)

    /** Parse DIMACS CNF [text] into a [CnfDocument]. */
    fun parse(
        text: String,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): CnfDocument = parse(StringCharSource(text), semanticOverrides)

    /** Parse a DIMACS CNF [source] into a [CnfDocument], consuming it line by line. */
    fun parse(
        source: CharSource,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): CnfDocument {
        val semantics = dimacsSemantics.resolve(semanticOverrides)
        val reader = ClauseReader()
        reader.read(source)
        return CnfDocument(reader.numVars, reader.hard, reader.triviallyUnsat, semantics)
    }

    /** Parse `.wcnf` into a [WcnfDocument]. */
    fun parseWcnf(
        text: String,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): WcnfDocument = parseWcnf(StringCharSource(text), semanticOverrides)

    /** Parse a `.wcnf` [source] into a [WcnfDocument], consuming it line by line. */
    fun parseWcnf(
        source: CharSource,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): WcnfDocument {
        val semantics = wcnfSemantics.resolve(semanticOverrides)
        val soft = mutableListOf<WeightedCnfClause>()
        val reader = ClauseReader(soft)
        reader.read(source)
        return WcnfDocument(reader.numVars, reader.hard, soft, reader.triviallyUnsat, reader.fixedCost, semantics)
    }

    private class ClauseReader(private val soft: MutableList<WeightedCnfClause>? = null) {
        private val format = if (soft == null) "cnf" else "wcnf"
        private val role = if (soft == null) "DIMACS literal" else "wcnf literal"
        private val lits = IntArrayList()
        private var header: Header? = null
        private var parsedClauses = 0
        val hard = mutableListOf<IntArray>()
        var numVars = 0
        var triviallyUnsat = false
        var fixedCost = 0L

        // A percent sign starts a comment before the body and the SATLIB trailer inside it.
        @Suppress("CyclomaticComplexMethod")
        fun read(source: CharSource) {
            var inBody = false
            run {
                source.forEachLine { buf, lineStart, lineEnd ->
                    var s = lineStart
                    var e = lineEnd
                    while (s < e && isInlineSpace(buf[s])) s++
                    while (e > s && isInlineSpace(buf[e - 1])) e--
                    if (s == e || buf[s] == 'c') return@forEachLine
                    if (buf[s] == '%') {
                        if (inBody) return@run
                        return@forEachLine
                    }
                    if (isHeaderPrefix(buf, s, e)) {
                        readHeader(buf.substring(s, e), inBody)
                    } else {
                        dimacsRequire(soft != null || header != null) {
                            "DIMACS body before `p cnf` header: '${buf.substring(s, e)}'"
                        }
                        readLine(buf, s, e)
                    }
                    inBody = true
                }
            }
            dimacsRequire(lits.isEmpty()) { "DIMACS file ends mid-clause (no terminating 0)" }
            dimacsRequire(soft != null || header != null) { "DIMACS file has no `p cnf` header" }
            header?.let {
                dimacsRequire(parsedClauses == it.clauses) {
                    "DIMACS header declares ${it.clauses} clauses, found $parsedClauses"
                }
            }
        }

        private fun readHeader(line: String, inBody: Boolean) {
            dimacsRequire(!inBody) {
                if (header == null) "DIMACS `p wcnf` header must precede clauses"
                else "DIMACS file has more than one `p $format` header"
            }
            val counts = parseHeader(line, format, if (soft == null) 4..4 else 4..5)
            header = counts
            numVars = counts.variables
        }

        // CNF clauses may span lines or share a line. Each WCNF line carries one weight and one complete clause.
        @Suppress("CyclomaticComplexMethod")
        private fun readLine(buf: CharSequence, start: Int, end: Int) {
            var pos = start
            var weight = 0L
            var isHard = true
            val counts = header
            if (soft != null) {
                while (pos < end && !isInlineSpace(buf[pos])) pos++
                if (pos - start != 1 || buf[start] != 'h') {
                    weight = parseWeightToken(buf, start, pos)
                    isHard = counts != null && weight >= counts.top
                }
            }
            while (pos < end) {
                while (pos < end && isInlineSpace(buf[pos])) pos++
                if (pos >= end) break
                val token = pos
                while (pos < end && !isInlineSpace(buf[pos])) pos++
                val lit = parseLiteralToken(buf, token, pos, role)
                if (lit == 0) {
                    dimacsRequire(soft == null || pos == end) {
                        "wcnf clause has trailing tokens after 0: '${buf.substring(start, end)}'"
                    }
                    finishClause(isHard, weight)
                    if (soft != null) return
                    continue
                }
                val v = (if (lit < 0) -lit else lit) - 1
                if (counts == null) {
                    dimacsRequire(v <= Lit.MAX_VARIABLE) {
                        "wcnf literal index exceeds the supported literal range: '${buf.substring(token, pos)}'"
                    }
                    if (v + 1 > numVars) numVars = v + 1
                } else {
                    dimacsRequire(v in 0 until numVars) { "Literal $lit out of range [1, $numVars]" }
                }
                lits.add(Lit.make(v, positive = lit > 0))
            }
            dimacsRequire(soft == null) { "wcnf clause not terminated by 0: '${buf.substring(start, end)}'" }
        }

        private fun finishClause(isHard: Boolean, weight: Long) {
            parsedClauses++
            when {
                isHard && lits.isEmpty() -> triviallyUnsat = true
                isHard -> hard.add(lits.toIntArray())
                weight == 0L -> Unit
                // An empty soft clause is always falsified, so every solution pays its weight.
                lits.isEmpty() -> {
                    dimacsRequire(fixedCost <= Long.MAX_VALUE - weight) {
                        "DIMACS wcnf fixed objective cost exceeds the supported 64-bit range"
                    }
                    fixedCost += weight
                }
                else -> checkNotNull(soft).add(WeightedCnfClause(weight, lits.toIntArray()))
            }
            lits.clear()
        }
    }

    private fun parseHeader(line: String, format: String, fields: IntRange): Header {
        val parts = line.splitWhitespace()
        dimacsRequire(parts.size in fields && parts[1] == format) {
            val top = if (fields.last == 5) " [<top>]" else ""
            "Expected `p $format <nvars> <nclauses>$top` header, got: '$line'"
        }
        val variables = dimacsInt(parts[2], "`p $format` variable count")
        val clauses = dimacsInt(parts[3], "`p $format` clause count")
        dimacsRequire(variables in 0..Lit.MAX_BOOL_VARS) {
            "DIMACS `p $format` variable count must be in [0, ${Lit.MAX_BOOL_VARS}]: $variables"
        }
        dimacsRequire(clauses >= 0) { "DIMACS `p $format` clause count must be non-negative" }
        if (parts.size < 5) return Header(variables, clauses, HARD_WEIGHT_SENTINEL)
        val top = parts[4].toLongOrNull()
            ?: dimacsError("DIMACS `p $format` top is not a 64-bit integer: '${parts[4]}'")
        dimacsRequire(top > 0) { "DIMACS `p $format` top must be positive: $top" }
        return Header(variables, clauses, top)
    }

    private fun isInlineSpace(ch: Char): Boolean =
        ch == ' ' || ch == '\t' || ((ch < ' ' || ch >= '\u0085') && ch.isWhitespace())

    private fun isHeaderPrefix(buf: CharSequence, start: Int, end: Int): Boolean =
        start + 1 < end && buf[start] == 'p' && (buf[start + 1] == ' ' || buf[start + 1] == '\t')

    private fun parseWeightToken(buf: CharSequence, start: Int, end: Int): Long {
        val weight = parseToken(buf, start, end, "wcnf weight")
        dimacsRequire(weight >= 0L) { "DIMACS wcnf weight must be non-negative: $weight" }
        return weight
    }

    // Zero ends a clause.
    private fun parseLiteralToken(buf: CharSequence, start: Int, end: Int, role: String): Int {
        val literal = parseToken(buf, start, end, role)
        dimacsRequire(literal in -Int.MAX_VALUE..Int.MAX_VALUE) {
            "$role index exceeds the supported 32-bit range: '${buf.substring(start, end)}'"
        }
        return literal.toInt()
    }

    private fun parseToken(buf: CharSequence, start: Int, end: Int, role: String): Long {
        fun unparseable(): Nothing = dimacsError("Unparseable $role: '${buf.substring(start, end)}'")
        return scanLong(
            start, end, charAt = { buf[it] }, stoppedAt = { if (it != end) unparseable() }, invalid = { unparseable() },
        )
    }
}
