package com.eignex.klause.formats.dimacs

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.collections.IntArrayList
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence
import kotlin.math.abs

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

    private enum class Section { HEADER, BODY, TRAILER }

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
        var numVars = -1
        var declaredClauses = -1
        var parsedClauses = 0
        val clauses = mutableListOf<IntArray>()
        var triviallyUnsat = false
        var section = Section.HEADER

        @Suppress("DoubleMutabilityForCollection")
        var current: IntArrayList? = null
        for (rawLine in source.lineSequence()) {
            val line = rawLine.trim()
            if (line.isEmpty() || line.startsWith("c")) continue
            when (section) {
                Section.TRAILER -> break

                Section.HEADER -> {
                    // Pre-header `%` lines are comments; only a post-header `%` opens the SATLIB trailer.
                    if (line.startsWith("%")) continue
                    if (!line.startsWith("p ") && !line.startsWith("p\t")) {
                        dimacsError("DIMACS body before `p cnf` header: '$rawLine'")
                    }
                    val parts = line.splitWhitespace()
                    dimacsRequire(parts.size == 4 && parts[1] == "cnf") {
                        "Expected `p cnf <nvars> <nclauses>` header, got: '$rawLine'"
                    }
                    numVars = dimacsInt(parts[2], "`p cnf` variable count")
                    declaredClauses = dimacsInt(parts[3], "`p cnf` clause count")
                    dimacsRequire(numVars in 0..Lit.MAX_BOOL_VARS) {
                        "DIMACS `p cnf` variable count must be in [0, ${Lit.MAX_BOOL_VARS}]: $numVars"
                    }
                    dimacsRequire(declaredClauses >= 0) { "DIMACS `p cnf` clause count must be non-negative" }
                    section = Section.BODY
                    continue
                }

                Section.BODY -> {
                    if (line.startsWith("%")) {
                        section = Section.TRAILER
                        continue
                    }
                    if (line.startsWith("p ") || line.startsWith("p\t")) {
                        dimacsError("DIMACS file has more than one `p cnf` header")
                    }
                }
            }
            for (token in line.splitWhitespace()) {
                if (token.isEmpty()) continue
                val lit = token.toIntOrNull()
                    ?: dimacsError("Unparseable DIMACS token: '$token'")
                if (lit == 0) {
                    val acc = current
                    if (acc != null && !acc.isEmpty()) {
                        clauses += acc.toIntArray()
                    } else {
                        triviallyUnsat = true
                    }
                    parsedClauses++
                    current = null
                } else {
                    dimacsRequire(lit != Int.MIN_VALUE) {
                        "DIMACS literal index exceeds the supported 32-bit range: '$token'"
                    }
                    val v = abs(lit) - 1
                    dimacsRequire(v in 0 until numVars) {
                        "Literal $lit out of range [1, $numVars]"
                    }
                    val accum = current ?: IntArrayList().also { current = it }
                    accum.add(Lit.make(v, positive = lit > 0))
                }
            }
        }
        dimacsRequire(current == null) { "DIMACS file ends mid-clause (no terminating 0)" }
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

    private inline fun readWcnf(
        source: CharSource,
        hardClause: (IntArray) -> Unit,
        softClause: (Long, IntArray) -> Unit,
    ): WcnfCounts {
        var numVars = -1
        var declaredClauses = -1
        var parsedClauses = 0
        var top: Long? = null
        var hasOldHeader = false
        // An empty hard clause is unsatisfiable; an empty soft clause is always falsified, so its
        // weight is a fixed cost every solution pays.
        var triviallyUnsat = false
        var fixedCost = 0L
        var section = Section.HEADER

        for (rawLine in source.lineSequence()) {
            val line = rawLine.trim()
            if (line.isEmpty() || line.startsWith("c")) continue
            when (section) {
                Section.TRAILER -> break

                Section.HEADER -> {
                    if (line.startsWith("%")) continue
                    if (line.startsWith("p ") || line.startsWith("p\t")) {
                        val parts = line.splitWhitespace()
                        dimacsRequire((parts.size == 4 || parts.size == 5) && parts[1] == "wcnf") {
                            "Expected `p wcnf <nvars> <nclauses> [<top>]` header, got: '$rawLine'"
                        }
                        numVars = dimacsInt(parts[2], "`p wcnf` variable count")
                        declaredClauses = dimacsInt(parts[3], "`p wcnf` clause count")
                        dimacsRequire(numVars in 0..Lit.MAX_BOOL_VARS) {
                            "DIMACS `p wcnf` variable count must be in [0, ${Lit.MAX_BOOL_VARS}]: $numVars"
                        }
                        dimacsRequire(declaredClauses >= 0) { "DIMACS `p wcnf` clause count must be non-negative" }
                        if (parts.size >= 5) {
                            top = parts[4].toLongOrNull() ?: dimacsError(
                                "DIMACS `p wcnf` top is not a 64-bit integer: '${parts[4]}'",
                            )
                            dimacsRequire(top > 0) { "DIMACS `p wcnf` top must be positive: $top" }
                        }
                        hasOldHeader = true
                        section = Section.BODY
                        continue
                    }
                    section = Section.BODY
                }

                Section.BODY -> {
                    if (line.startsWith("%")) {
                        section = Section.TRAILER
                        continue
                    }
                    if (line.startsWith("p ") || line.startsWith("p\t")) {
                        dimacsError(
                            if (hasOldHeader) "DIMACS file has more than one `p wcnf` header"
                            else "DIMACS `p wcnf` header must precede clauses",
                        )
                    }
                }
            }
            val tokens = line.splitWhitespace()
            if (tokens.isEmpty()) continue
            val isHard: Boolean
            val weight: Long
            val litStart: Int
            if (tokens[0] == "h") {
                isHard = true
                weight = 0L
                litStart = 1
            } else {
                weight = tokens[0].toLongOrNull()
                    ?: dimacsError("Unparseable wcnf weight: '${tokens[0]}'")
                dimacsRequire(weight >= 0) { "DIMACS wcnf weight must be non-negative: $weight" }
                isHard = hasOldHeader && weight >= (top ?: HARD_WEIGHT_SENTINEL)
                litStart = 1
            }
            val lits = IntArrayList()
            var terminated = false
            var i = litStart
            while (i < tokens.size) {
                val tok = tokens[i]
                val lit = tok.toIntOrNull() ?: dimacsError("Unparseable wcnf literal: '$tok'")
                i++
                if (lit == 0) {
                    terminated = true
                    break
                }
                dimacsRequire(lit != Int.MIN_VALUE) { "wcnf literal index exceeds the supported 32-bit range: '$tok'" }
                val v = abs(lit) - 1
                // Headerless files grow the variable count to fit; a header bounds it, as in CNF.
                if (hasOldHeader) {
                    dimacsRequire(v in 0 until numVars) { "Literal $lit out of range [1, $numVars]" }
                } else {
                    dimacsRequire(v <= Lit.MAX_VARIABLE) {
                        "wcnf literal index exceeds the supported literal range: '$tok'"
                    }
                    if (v + 1 > numVars) numVars = v + 1
                }
                lits.add(Lit.make(v, positive = lit > 0))
            }
            dimacsRequire(terminated) { "wcnf clause not terminated by 0: '$rawLine'" }
            dimacsRequire(i == tokens.size) { "wcnf clause has trailing tokens after 0: '$rawLine'" }
            val clauseLits = lits.toIntArray()
            parsedClauses++
            when {
                isHard && clauseLits.isEmpty() -> triviallyUnsat = true

                isHard -> hardClause(clauseLits)

                // A zero-weight soft clause contributes no cost and imposes no constraint.
                weight == 0L -> Unit

                clauseLits.isEmpty() -> {
                    dimacsRequire(fixedCost <= Long.MAX_VALUE - weight) {
                        "DIMACS wcnf fixed objective cost exceeds the supported 64-bit range"
                    }
                    fixedCost += weight
                }

                else -> softClause(weight, clauseLits)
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
}
