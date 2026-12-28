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
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    fun parse(
        source: CharSource,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): CnfDocument {
        val semantics = dimacsSemantics.resolve(semanticOverrides)
        var numVars = -1
        var declaredClauses = -1
        var parsedClauses = 0
        val clauses = mutableListOf<IntArray>()
        var triviallyUnsat = false
        val current = IntArrayList()
        var inClause = false

        forEachBodyLine(
            source,
            repeatedHeader = { "DIMACS file has more than one `p cnf` header" },
            header = { line ->
                val counts = parseHeader(line, "cnf", 4..4)
                    ?: dimacsError("DIMACS body before `p cnf` header: '$line'")
                numVars = counts.variables
                declaredClauses = counts.clauses
                true
            },
        ) { buf, s, e ->
            var pos = s
            while (pos < e) {
                while (pos < e && isInlineSpace(buf[pos])) pos++
                if (pos >= e) break
                val tokStart = pos
                while (pos < e && !isInlineSpace(buf[pos])) pos++
                val lit = parseLiteralToken(buf, tokStart, pos, "DIMACS literal")
                if (lit == 0) {
                    if (inClause && !current.isEmpty()) {
                        clauses += current.toIntArray()
                    } else {
                        triviallyUnsat = true
                    }
                    parsedClauses++
                    current.clear()
                    inClause = false
                } else {
                    val v = (if (lit < 0) -lit else lit) - 1
                    dimacsRequire(v in 0 until numVars) {
                        "Literal $lit out of range [1, $numVars]"
                    }
                    current.add(Lit.make(v, positive = lit > 0))
                    inClause = true
                }
            }
        }
        dimacsRequire(!inClause) { "DIMACS file ends mid-clause (no terminating 0)" }
        dimacsRequire(numVars >= 0) { "DIMACS file has no `p cnf` header" }
        dimacsRequire(parsedClauses == declaredClauses) {
            "DIMACS header declares $declaredClauses clauses, found $parsedClauses"
        }
        return CnfDocument(numVars, clauses, triviallyUnsat, semantics)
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
        val hardClauses = mutableListOf<IntArray>()
        val softClauses = mutableListOf<WeightedCnfClause>()
        val counts = readWcnf(source, { hardClauses.add(it) }) { weight, literals ->
            softClauses.add(WeightedCnfClause(weight, literals))
        }
        return WcnfDocument(
            counts.variables, hardClauses, softClauses, counts.unsatisfiable, counts.fixedCost, semantics,
        )
    }

    private class WcnfCounts(val variables: Int, val unsatisfiable: Boolean, val fixedCost: Long)

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private inline fun readWcnf(
        source: CharSource,
        hardClause: (IntArray) -> Unit,
        softClause: (Long, IntArray) -> Unit,
    ): WcnfCounts {
        var numVars = -1
        var declaredClauses = -1
        var parsedClauses = 0
        var topWeight = HARD_WEIGHT_SENTINEL
        var hasOldHeader = false
        // An empty hard clause is unsatisfiable; an empty soft clause is always falsified, so its
        // weight is a fixed cost every solution pays.
        var triviallyUnsat = false
        var fixedCost = 0L
        val lits = IntArrayList()

        forEachBodyLine(
            source,
            repeatedHeader = {
                if (hasOldHeader) {
                    "DIMACS file has more than one `p wcnf` header"
                } else {
                    "DIMACS `p wcnf` header must precede clauses"
                }
            },
            header = { line ->
                val counts = parseHeader(line, "wcnf", 4..5)
                if (counts != null) {
                    numVars = counts.variables
                    declaredClauses = counts.clauses
                    topWeight = counts.top
                    hasOldHeader = true
                }
                counts != null
            },
        ) { buf, s, e ->
            var pos = s
            while (pos < e && !isInlineSpace(buf[pos])) pos++
            val tokEnd = pos
            val isHard: Boolean
            val weight: Long
            if (tokEnd - s == 1 && buf[s] == 'h') {
                isHard = true
                weight = 0L
            } else {
                weight = parseWeightToken(buf, s, tokEnd)
                isHard = hasOldHeader && weight >= topWeight
            }
            lits.clear()
            var terminated = false
            while (pos < e) {
                while (pos < e && isInlineSpace(buf[pos])) pos++
                if (pos >= e) break
                val litStart = pos
                while (pos < e && !isInlineSpace(buf[pos])) pos++
                val lit = parseLiteralToken(buf, litStart, pos, "wcnf literal")
                if (lit == 0) {
                    terminated = true
                    break
                }
                val v = (if (lit < 0) -lit else lit) - 1
                // Headerless files grow the variable count to fit; a header bounds it, as in CNF.
                if (hasOldHeader) {
                    dimacsRequire(v in 0 until numVars) { "Literal $lit out of range [1, $numVars]" }
                } else {
                    dimacsRequire(v <= Lit.MAX_VARIABLE) {
                        "wcnf literal index exceeds the supported literal range: '${buf.substring(litStart, pos)}'"
                    }
                    if (v + 1 > numVars) numVars = v + 1
                }
                lits.add(Lit.make(v, positive = lit > 0))
            }
            dimacsRequire(terminated) { "wcnf clause not terminated by 0: '${buf.substring(s, e)}'" }
            while (pos < e && isInlineSpace(buf[pos])) pos++
            dimacsRequire(pos == e) {
                "wcnf clause has trailing tokens after 0: '${buf.substring(s, e)}'"
            }
            parsedClauses++
            when {
                isHard && lits.isEmpty() -> triviallyUnsat = true

                isHard -> hardClause(lits.toIntArray())

                // A zero-weight soft clause contributes no cost and imposes no constraint.
                weight == 0L -> Unit

                lits.isEmpty() -> {
                    dimacsRequire(fixedCost <= Long.MAX_VALUE - weight) {
                        "DIMACS wcnf fixed objective cost exceeds the supported 64-bit range"
                    }
                    fixedCost += weight
                }

                else -> softClause(weight, lits.toIntArray())
            }
        }
        if (numVars < 0) numVars = 0
        if (hasOldHeader) {
            dimacsRequire(parsedClauses == declaredClauses) {
                "DIMACS header declares $declaredClauses clauses, found $parsedClauses"
            }
        }

        return WcnfCounts(numVars, triviallyUnsat, fixedCost)
    }

    // Passes the trimmed range of every line after the header to [body]. [header] answers whether the first line
    // neither blank nor a comment was one; otherwise that line opens the body. A `%` starts a comment before that
    // point and the SATLIB trailer, which ends the document, after it.
    private inline fun forEachBodyLine(
        source: CharSource,
        repeatedHeader: () -> String,
        header: (String) -> Boolean,
        body: (buf: CharSequence, start: Int, end: Int) -> Unit,
    ) {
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
                if (inBody) {
                    if (isHeaderPrefix(buf, s, e)) dimacsError(repeatedHeader())
                } else {
                    inBody = true
                    if (header(buf.substring(s, e))) return@forEachLine
                }
                body(buf, s, e)
            }
        }
    }

    // Null when [line] does not start with `p`.
    private fun parseHeader(line: String, format: String, fields: IntRange): Header? {
        if (!isHeaderPrefix(line, 0, line.length)) return null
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
