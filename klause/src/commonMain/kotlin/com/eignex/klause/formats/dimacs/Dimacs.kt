package com.eignex.klause.formats.dimacs

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.collections.IntArrayList
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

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
    private const val INVALID_INT_TOKEN: Long = Long.MIN_VALUE

    private enum class Section { HEADER, BODY, TRAILER }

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
        var section = Section.HEADER
        val current = IntArrayList()
        var inClause = false

        forEachLine(source) { buf, lineStart, lineEnd ->
            var s = lineStart
            var e = lineEnd
            while (s < e && isInlineSpace(buf[s])) s++
            while (e > s && isInlineSpace(buf[e - 1])) e--
            if (s == e || buf[s] == 'c') return@forEachLine true
            when (section) {
                Section.TRAILER -> return@forEachLine false

                Section.HEADER -> {
                    // Pre-header `%` lines are comments; only a post-header `%` opens the SATLIB trailer.
                    if (buf[s] == '%') return@forEachLine true
                    if (!isHeaderPrefix(buf, s, e)) {
                        dimacsError("DIMACS body before `p cnf` header: '${buf.substring(lineStart, lineEnd)}'")
                    }
                    val parts = buf.substring(s, e).splitWhitespace()
                    dimacsRequire(parts.size == 4 && parts[1] == "cnf") {
                        "Expected `p cnf <nvars> <nclauses>` header, got: '${buf.substring(lineStart, lineEnd)}'"
                    }
                    numVars = dimacsInt(parts[2], "`p cnf` variable count")
                    declaredClauses = dimacsInt(parts[3], "`p cnf` clause count")
                    dimacsRequire(numVars in 0..Lit.MAX_BOOL_VARS) {
                        "DIMACS `p cnf` variable count must be in [0, ${Lit.MAX_BOOL_VARS}]: $numVars"
                    }
                    dimacsRequire(declaredClauses >= 0) { "DIMACS `p cnf` clause count must be non-negative" }
                    section = Section.BODY
                    return@forEachLine true
                }

                Section.BODY -> {
                    if (buf[s] == '%') {
                        section = Section.TRAILER
                        return@forEachLine true
                    }
                    if (isHeaderPrefix(buf, s, e)) {
                        dimacsError("DIMACS file has more than one `p cnf` header")
                    }
                }
            }
            var pos = s
            while (pos < e) {
                while (pos < e && isInlineSpace(buf[pos])) pos++
                if (pos >= e) break
                val tokStart = pos
                while (pos < e && !isInlineSpace(buf[pos])) pos++
                val parsed = parseIntToken(buf, tokStart, pos)
                if (parsed == INVALID_INT_TOKEN) {
                    dimacsError("Unparseable DIMACS token: '${buf.substring(tokStart, pos)}'")
                }
                val lit = parsed.toInt()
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
                    if (lit == Int.MIN_VALUE) {
                        dimacsError(
                            "DIMACS literal index exceeds the supported 32-bit range: " +
                                "'${buf.substring(tokStart, pos)}'",
                        )
                    }
                    val v = (if (lit < 0) -lit else lit) - 1
                    dimacsRequire(v in 0 until numVars) {
                        "Literal $lit out of range [1, $numVars]"
                    }
                    current.add(Lit.make(v, positive = lit > 0))
                    inClause = true
                }
            }
            true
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
        var section = Section.HEADER
        val lits = IntArrayList()

        forEachLine(source) { buf, lineStart, lineEnd ->
            var s = lineStart
            var e = lineEnd
            while (s < e && isInlineSpace(buf[s])) s++
            while (e > s && isInlineSpace(buf[e - 1])) e--
            if (s == e || buf[s] == 'c') return@forEachLine true
            when (section) {
                Section.TRAILER -> return@forEachLine false

                Section.HEADER -> {
                    if (buf[s] == '%') return@forEachLine true
                    if (isHeaderPrefix(buf, s, e)) {
                        val parts = buf.substring(s, e).splitWhitespace()
                        dimacsRequire((parts.size == 4 || parts.size == 5) && parts[1] == "wcnf") {
                            "Expected `p wcnf <nvars> <nclauses> [<top>]` header, got: " +
                                "'${buf.substring(lineStart, lineEnd)}'"
                        }
                        numVars = dimacsInt(parts[2], "`p wcnf` variable count")
                        declaredClauses = dimacsInt(parts[3], "`p wcnf` clause count")
                        dimacsRequire(numVars in 0..Lit.MAX_BOOL_VARS) {
                            "DIMACS `p wcnf` variable count must be in [0, ${Lit.MAX_BOOL_VARS}]: $numVars"
                        }
                        dimacsRequire(declaredClauses >= 0) { "DIMACS `p wcnf` clause count must be non-negative" }
                        if (parts.size >= 5) {
                            val top = parts[4].toLongOrNull() ?: dimacsError(
                                "DIMACS `p wcnf` top is not a 64-bit integer: '${parts[4]}'",
                            )
                            dimacsRequire(top > 0) { "DIMACS `p wcnf` top must be positive: $top" }
                            topWeight = top
                        }
                        hasOldHeader = true
                        section = Section.BODY
                        return@forEachLine true
                    }
                    section = Section.BODY
                }

                Section.BODY -> {
                    if (buf[s] == '%') {
                        section = Section.TRAILER
                        return@forEachLine true
                    }
                    if (isHeaderPrefix(buf, s, e)) {
                        dimacsError(
                            if (hasOldHeader) "DIMACS file has more than one `p wcnf` header"
                            else "DIMACS `p wcnf` header must precede clauses",
                        )
                    }
                }
            }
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
                val parsed = parseIntToken(buf, litStart, pos)
                if (parsed == INVALID_INT_TOKEN) {
                    dimacsError("Unparseable wcnf literal: '${buf.substring(litStart, pos)}'")
                }
                val lit = parsed.toInt()
                if (lit == 0) {
                    terminated = true
                    break
                }
                if (lit == Int.MIN_VALUE) {
                    dimacsError(
                        "wcnf literal index exceeds the supported 32-bit range: '${buf.substring(litStart, pos)}'",
                    )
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
            dimacsRequire(terminated) { "wcnf clause not terminated by 0: '${buf.substring(lineStart, lineEnd)}'" }
            while (pos < e && isInlineSpace(buf[pos])) pos++
            dimacsRequire(pos == e) {
                "wcnf clause has trailing tokens after 0: '${buf.substring(lineStart, lineEnd)}'"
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
            true
        }
        if (numVars < 0) numVars = 0
        if (hasOldHeader) {
            dimacsRequire(parsedClauses == declaredClauses) {
                "DIMACS header declares $declaredClauses clauses, found $parsedClauses"
            }
        }

        return WcnfCounts(numVars, triviallyUnsat, fixedCost)
    }

    // Stream lines directly out of CharSource chunks, copying into `carry` only when a line crosses a chunk boundary.
    private inline fun forEachLine(
        source: CharSource,
        action: (buf: CharSequence, start: Int, end: Int) -> Boolean,
    ) {
        val carry = StringBuilder()
        while (true) {
            val chunk = source.next()
            if (chunk == null) {
                if (carry.isNotEmpty()) {
                    val end = if (carry[carry.length - 1] == '\r') carry.length - 1 else carry.length
                    action(carry, 0, end)
                }
                return
            }
            var start = 0
            val len = chunk.length
            while (start < len) {
                val nl = chunk.indexOf('\n', start)
                if (nl < 0) {
                    carry.append(chunk, start, len)
                    break
                }
                val keepGoing = if (carry.isEmpty()) {
                    val end = if (nl > start && chunk[nl - 1] == '\r') nl - 1 else nl
                    action(chunk, start, end)
                } else {
                    carry.append(chunk, start, nl)
                    val end = if (carry.isNotEmpty() && carry[carry.length - 1] == '\r') {
                        carry.length - 1
                    } else {
                        carry.length
                    }
                    val res = action(carry, 0, end)
                    carry.setLength(0)
                    res
                }
                if (!keepGoing) return
                start = nl + 1
            }
        }
    }

    private fun isInlineSpace(ch: Char): Boolean =
        ch == ' ' || ch == '\t' || ((ch < ' ' || ch >= '\u0085') && ch.isWhitespace())

    private fun isHeaderPrefix(buf: CharSequence, start: Int, end: Int): Boolean =
        start + 1 < end && buf[start] == 'p' && (buf[start + 1] == ' ' || buf[start + 1] == '\t')

    private fun parseWeightToken(buf: CharSequence, start: Int, end: Int): Long {
        if (start >= end) dimacsError("Unparseable wcnf weight: ''")
        var i = start
        val first = buf[i]
        if (first == '-') {
            val token = buf.substring(start, end)
            val weight = token.toLongOrNull() ?: dimacsError("Unparseable wcnf weight: '$token'")
            dimacsRequire(weight >= 0L) { "DIMACS wcnf weight must be non-negative: $weight" }
            return weight
        }
        if (first == '+') {
            i++
            if (i >= end) dimacsError("Unparseable wcnf weight: '${buf.substring(start, end)}'")
        }
        var value = 0L
        val maxBeforeMul = Long.MAX_VALUE / 10L
        while (i < end) {
            val d = buf[i] - '0'
            if (d !in 0..9 || value > maxBeforeMul) {
                dimacsError("Unparseable wcnf weight: '${buf.substring(start, end)}'")
            }
            val shifted = value * 10L
            if (shifted > Long.MAX_VALUE - d) {
                dimacsError("Unparseable wcnf weight: '${buf.substring(start, end)}'")
            }
            value = shifted + d
            i++
        }
        return value
    }

    // Returns the parsed 32-bit signed integer widened to Long, or INVALID_INT_TOKEN if malformed or out of Int range.
    @Suppress("ReturnCount")
    private fun parseIntToken(buf: CharSequence, start: Int, end: Int): Long {
        if (start >= end) return INVALID_INT_TOKEN
        var i = start
        val first = buf[i]
        val negative: Boolean
        val limit: Int
        when (first) {
            '-' -> {
                negative = true
                limit = Int.MIN_VALUE
                i++
            }
            '+' -> {
                negative = false
                limit = -Int.MAX_VALUE
                i++
            }
            else -> {
                negative = false
                limit = -Int.MAX_VALUE
            }
        }
        if (i >= end) return INVALID_INT_TOKEN
        val multMin = limit / 10
        var result = 0
        while (i < end) {
            val d = buf[i] - '0'
            if (d !in 0..9 || result < multMin) return INVALID_INT_TOKEN
            result *= 10
            if (result < limit + d) return INVALID_INT_TOKEN
            result -= d
            i++
        }
        return if (negative) result.toLong() else (-result).toLong()
    }
}
