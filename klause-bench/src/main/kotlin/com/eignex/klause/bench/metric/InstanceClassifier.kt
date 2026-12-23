package com.eignex.klause.bench.metric

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.lab.LabInputs
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import java.io.File
import java.nio.file.Path

// Read from the raw source without compiling, so a whole-corpus pass stays flat in memory.
internal data class InstanceFeatures(
    val format: String,
    val structure: String,
    val numGlobal: Int,
    val numLinear: Int,
    val boolHeavy: Boolean,
    // An SMT-LIB `(set-logic …)` or the MPS/LP integrality class (`MIP`/`LP`); blank when classified by structure.
    val logic: String = "",
    // Named problem sets are drawn per theme.
    val themes: Set<String> = emptySet(),
)

// Approximate by design (regex counts, never a klause `Problem`): it feeds `select features=true`, offline feature
// indexes and set drawing, not the solver.
internal object InstanceClassifier {
    private val MZN_SCHEDULING = listOf(
        "cumulative", "cumulative_opt", "disjunctive", "disjunctive_strict", "disjunctive_opt",
        "disjunctive_strict_opt", "unary", "no_overlap", "alternative", "span",
    )
    private val MZN_ROUTING = listOf(
        "circuit", "subcircuit", "bounded_path", "bounded_dpath", "path", "dpath", "connected",
        "dconnected", "dag", "tree", "dtree", "steiner", "dsteiner",
    )
    private val MZN_PACKING = listOf(
        "bin_packing", "bin_packing_capa", "bin_packing_load", "knapsack", "diffn", "diffn_k",
        "diffn_nonstrict", "diffn_nonstrict_k", "geost", "geost_bb",
    )

    // Either the `.mzn` name or a flattened `_int` form.
    private val MZN_GLOBALS = (
        MZN_SCHEDULING + MZN_ROUTING + MZN_PACKING + listOf(
            "all_different", "alldifferent", "all_different_except_0", "alldifferent_except_0",
            "alldifferent_except", "symmetric_all_different", "all_equal", "table", "element",
            "global_cardinality", "global_cardinality_closed", "global_cardinality_low_up",
            "global_cardinality_low_up_closed", "distribute", "count", "count_eq", "count_geq",
            "count_gt", "count_leq", "count_lt", "count_neq", "at_most", "at_least", "exactly",
            "at_most1", "among", "nvalue", "inverse", "int_set_channel", "regular", "regular_nfa",
            "cost_regular", "mdd", "mdd_nondet", "cost_mdd", "lex_less", "lex_lesseq", "lex_greater",
            "lex_greatereq", "lex_chain", "lex_chain_less", "lex_chain_lesseq", "lex_chain_greater",
            "lex_chain_greatereq", "increasing", "decreasing", "strictly_increasing",
            "strictly_decreasing", "value_precede", "value_precede_chain", "seq_precede_chain",
            "sort", "arg_sort", "arg_max", "arg_min", "maximum", "minimum", "network_flow",
            "network_flow_cost", "sliding_sum", "member", "partition_set", "disjoint", "all_disjoint",
        )
        ).distinct()

    private val XCSP_SCHEDULING = setOf("cumulative", "noOverlap")
    private val XCSP_ROUTING = setOf("circuit", "path", "tree", "dag")
    private val XCSP_PACKING = setOf("binPacking", "knapsack")
    private val XCSP_GLOBALS = XCSP_SCHEDULING + XCSP_ROUTING + XCSP_PACKING + setOf(
        "allDifferent", "allEqual", "notAllEqual", "element", "extension", "count", "nValues",
        "cardinality", "regular", "mdd", "channel", "ordered", "lex", "maximum", "minimum",
        "maximumArg", "minimumArg", "precedence", "stretch", "balance", "spread", "deviation",
        "flow", "cut",
    )

    // open-int: integer variables without a finite domain. linear-real / nonlinear-real: real variables under linear /
    // polynomial constraints. mip: MPS/LP/NL with integer columns. scheduling, routing, packing: a matching global;
    // globals: any other global; finite-cp: finite-domain CP without globals. nonlinear-int, arrays, bitvectors,
    // datatypes, free-functions: declared SMT theories.
    val THEMES = listOf(
        "open-int", "linear-real", "nonlinear-real", "mip", "scheduling", "routing", "packing", "globals",
        "finite-cp", "sat", "maxsat", "pb", "nonlinear-int", "arrays", "bitvectors", "datatypes", "free-functions",
    )

    // `globals` is for an instance with globals but none of these.
    private val STRUCTURED = setOf("scheduling", "routing", "packing")

    private val MZN_GLOBAL_REGEX = wordAlternation(MZN_GLOBALS)
    private val MZN_SCHEDULING_REGEX = wordAlternation(MZN_SCHEDULING)
    private val MZN_ROUTING_REGEX = wordAlternation(MZN_ROUTING)
    private val MZN_PACKING_REGEX = wordAlternation(MZN_PACKING)
    private val MZN_LINEAR_REGEX = Regex("""\b(?:int|bool)_lin_(?:eq|le|ne)\b|\bsum\s*\(""")
    private val MZN_BOOL_DECL_REGEX = Regex("""\bvar\s+bool\b""")
    private val MZN_INT_DECL_REGEX = Regex("""\bvar\s+(?:int|\d|-|\{|[a-zA-Z_]+\s*\.\.)""")
    private val MZN_OPEN_INT_REGEX = Regex("""\bvar\s+int\b""")
    private val MZN_REAL_REGEX = Regex("""\bvar\s+(?:float\b|-?\d+\.\d+\s*\.\.)""")

    private val XCSP_BOOL_DOMAIN_REGEX = Regex("""\b0\.\.1\b""")

    private val SMT_LOGIC_REGEX = Regex("""\(set-logic\s+([A-Za-z0-9_]+)\)""")
    private val SMT_ASSERT_REGEX = Regex("""\(assert\b""")
    private val SMT_REAL_SORT_REGEX = Regex("""\bReal\b""")
    private val SMT_INT_SORT_REGEX = Regex("""\bInt\b""")
    private val SMT_BV_REGEX = Regex("""\bBitVec\b""")
    private val SMT_ARRAY_REGEX = Regex("""\bArray\b""")
    private val SMT_DT_REGEX = Regex("""\(declare-datatypes?\b""")
    private val SMT_TRANSCENDENTAL_REGEX = Regex("""\(\s*(?:sin|cos|tan|asin|acos|atan|exp|log|sqrt|pow|\^)(?=\s|\()""")
    private val SMT_NONLINEAR_MUL_REGEX =
        Regex("""\(\s*\*\s+(?!-?\d+(?:\.\d+)?(?:\s|\)))[^\s()]+\s+(?!-?\d+(?:\.\d+)?(?:\s|\)))""")

    private val MPS_INTEGER_BOUNDS = setOf("BV", "LI", "UI", "SI")
    private val MPS_QUADRATIC_SECTIONS = setOf("QUADOBJ", "QMATRIX", "QCMATRIX", "QSECTION")
    private const val MAX_TRACKED_CONTINUOUS_COLUMNS = 250_000
    private val LP_INTEGER_HEADERS = setOf(
        "general", "generals", "gen", "integer", "integers", "binary", "binaries", "bin",
        "semi-continuous", "semicontinuous", "semis", "semi",
    )
    private val LP_SECTION_BREAKERS = setOf(
        "end", "bounds", "bound", "s.t.", "st", "maximize", "minimize", "max", "min", "sos", "pwl",
    )
    private val LP_EXPRESSION_SECTIONS = setOf("maximize", "minimize", "max", "min", "s.t.", "st")
    private val LP_CONSTRAINT_OPERATORS = setOf("<=", ">=", "=", "+", "-")
    private val LP_NONLINEAR_OP_REGEX = Regex(
        """\b(?:POW|EXP|EXPA|LOG|LOGA|LOG_\d+(?:\.\d+)?|SIN|COS|TAN|SQRT|POLY|LOGISTIC|NORM)\b|\^""",
        RegexOption.IGNORE_CASE,
    )
    private val LP_QUADRATIC_TERM_REGEX = Regex("""\[|\^|\*""")
    private val WHITESPACE_REGEX = Regex("""\s+""")

    // Deterministic features that depend only on format and collection identity, needing no source bytes.
    fun classifyDeclared(format: Format, collection: String): InstanceFeatures? = when (format) {
        Format.DIMACS -> InstanceFeatures("dimacs", "sat", 0, 0, boolHeavy = true, themes = setOf("sat"))
        Format.WCNF -> InstanceFeatures("wcnf", "sat", 0, 0, boolHeavy = true, themes = setOf("maxsat"))
        Format.OPB -> InstanceFeatures("opb", "pseudo-boolean", 0, 0, boolHeavy = true, themes = setOf("pb"))
        Format.SMTLIB -> if (collection.startsWith("smtlib-")) {
            val logic = collection.removePrefix("smtlib-").uppercase()
            val themes = smtThemes(logic)
            if (themes.isNotEmpty()) {
                InstanceFeatures("smtlib", "arithmetic", 0, 0, boolHeavy = false, logic = logic, themes = themes)
            } else {
                null
            }
        } else {
            null
        }
        else -> null
    }

    fun classify(ref: ProblemRef): InstanceFeatures? = runCatching {
        val file = CorpusFetcher.resolve(ref.source)
        val includeDirs = if (ref.format == Format.MINIZINC) CorpusFetcher.includeDirs(ref.source) else emptyList()
        classifyFile(ref.format, file, includeDirs)
    }.getOrNull()

    fun classifyFile(format: Format, file: File, includeDirs: List<File> = emptyList()): InstanceFeatures =
        when (format) {
            Format.MPS -> CorpusFiles.open(file).bufferedReader().use { reader -> mpsLines(reader.lineSequence()) }
            Format.XCSP3 -> CorpusFiles.open(file).bufferedReader().use { reader -> xcsp3Lines(reader.lineSequence()) }
            Format.LP -> CorpusFiles.open(file).bufferedReader().use { reader -> lpLines(reader.lineSequence()) }
            Format.AMPL_NL -> CorpusFiles.open(file).bufferedReader().use { reader ->
                amplNlLines(reader.lineSequence())
            }
            Format.MINIZINC -> fromSource(Format.MINIZINC, readMinizincWithIncludes(file, includeDirs))
            else -> fromSource(format, CorpusFiles.readText(file))
        }

    fun fromSource(format: Format, text: String): InstanceFeatures {
        if (format == Format.MPS) return mpsLines(text.lineSequence())
        if (format == Format.XCSP3) return xcsp3Lines(text.lineSequence())
        if (format == Format.LP) return lpLines(text.lineSequence())
        if (format == Format.AMPL_NL) return amplNlLines(text.lineSequence())
        val fmt = format.name.lowercase()
        val effectiveText = if (format == Format.MINIZINC) stripMinizincComments(text) else text
        val features = when (format) {
            Format.MINIZINC -> minizinc(fmt, effectiveText)
            Format.OPB -> pseudoBoolean(fmt, effectiveText)
            Format.DIMACS -> sat(fmt, effectiveText)
            Format.SMTLIB -> smtlib(fmt, effectiveText)
            Format.WCNF -> InstanceFeatures(fmt, "sat", 0, 0, boolHeavy = true)
            Format.JSON_SCHEMA -> InstanceFeatures(fmt, "arithmetic", 0, 0, boolHeavy = false)
            else -> InstanceFeatures(fmt, "arithmetic", 0, 0, boolHeavy = false)
        }
        return features.copy(themes = themes(format, effectiveText, features))
    }

    private fun themes(format: Format, text: String, features: InstanceFeatures): Set<String> = buildSet {
        when (format) {
            Format.MINIZINC -> {
                if (MZN_OPEN_INT_REGEX.containsMatchIn(text)) add("open-int")
                if (MZN_REAL_REGEX.containsMatchIn(text)) add("linear-real")
                if (MZN_SCHEDULING_REGEX.containsMatchIn(text)) add("scheduling")
                if (MZN_ROUTING_REGEX.containsMatchIn(text)) add("routing")
                if (MZN_PACKING_REGEX.containsMatchIn(text)) add("packing")
                if (features.numGlobal > 0 && none { it in STRUCTURED }) add("globals")
                if (isEmpty()) add("finite-cp")
            }

            Format.SMTLIB -> {
                val declared = smtThemes(features.logic)
                if (declared.isNotEmpty()) addAll(declared) else addAll(inferSmtThemes(text))
            }

            Format.DIMACS -> add("sat")

            Format.WCNF -> add("maxsat")

            Format.OPB -> add("pb")

            Format.JSON_SCHEMA -> {
                if (""""type":"number"""" in text || """"type": "number"""" in text) {
                    add("linear-real")
                } else {
                    add("finite-cp")
                }
            }

            else -> Unit
        }
    }

    fun smtThemes(logic: String): Set<String> = buildSet {
        if (logic.isEmpty() || logic == "ALL" || logic == "QF_ALL") return@buildSet
        val quantified = !logic.startsWith("QF_")
        val theory = logic.removePrefix("QF_")
        if (!theory.all { it in 'A'..'Z' }) return@buildSet
        if (listOf("LIA", "IDL", "LIRA", "NIA", "NIRA", "EIA").any(theory::endsWith)) add("open-int")
        if (listOf("LRA", "RDL", "LIRA").any(theory::endsWith)) add("linear-real")
        if (listOf("NIA", "NIRA", "EIA").any(theory::endsWith)) add("nonlinear-int")
        if (listOf("NRA", "NIRA").any(theory::endsWith)) add("nonlinear-real")
        if (theory.startsWith("A")) add("arrays")
        if ("BV" in theory) add("bitvectors")
        if ("DT" in theory) add("datatypes")
        if ("FP" in theory) add("floating-point")
        if (theory == "S" || theory == "SLIA" || theory == "SNIA") add("strings")
        if ("UF" in theory) add("free-functions")
        if (quantified && isNotEmpty()) add("quantifiers")
    }

    // Fallback for scripts declaring `(set-logic ALL)` or omitting `(set-logic …)`.
    private fun inferSmtThemes(text: String): Set<String> = buildSet {
        val code = text.lineSequence().joinToString("\n") { it.substringBefore(';') }
        val hasReal = SMT_REAL_SORT_REGEX.containsMatchIn(code)
        val hasInt = SMT_INT_SORT_REGEX.containsMatchIn(code)
        val hasNonlinear =
            SMT_TRANSCENDENTAL_REGEX.containsMatchIn(code) || SMT_NONLINEAR_MUL_REGEX.containsMatchIn(code)
        if (hasInt) {
            add("open-int")
            if (hasNonlinear && !hasReal) add("nonlinear-int")
        }
        if (hasReal) {
            add(if (hasNonlinear) "nonlinear-real" else "linear-real")
        }
        if (SMT_ARRAY_REGEX.containsMatchIn(code)) add("arrays")
        if (SMT_BV_REGEX.containsMatchIn(code)) add("bitvectors")
        if (SMT_DT_REGEX.containsMatchIn(code)) add("datatypes")
        if (isEmpty()) add("sat")
    }

    // Follows local relative `include "..."` model files beside the model or in includeDirs, skipping stdlib includes.
    fun readMinizincWithIncludes(file: File, includeDirs: List<File>): String {
        val directories = (listOfNotNull(file.parentFile) + includeDirs).distinct()
        val visited = HashSet<Path>()
        val combined = StringBuilder()
        fun append(current: File) {
            val real = runCatching { current.toPath().toRealPath() }.getOrElse { current.toPath().normalize() }
            if (!visited.add(real)) return
            val text = CorpusFiles.readText(current)
            if (combined.isNotEmpty()) combined.append('\n')
            combined.append(text)
            val searchDirs = (listOfNotNull(current.parentFile) + directories).distinct()
            for (included in LabInputs.includeNames(text)) {
                val rel = Path.of(included)
                if (rel.isAbsolute) continue
                val target = searchDirs.map { it.toPath().resolve(rel).toFile() }.firstOrNull { it.isFile }
                if (target != null) append(target)
            }
        }
        append(file)
        return combined.toString()
    }

    private fun stripMinizincComments(text: String): String {
        val out = StringBuilder(text.length)
        var i = 0
        while (i < text.length) {
            val c = text[i]
            when {
                c == '%' -> {
                    while (i < text.length && text[i] != '\n') i++
                }
                c == '/' && i + 1 < text.length && text[i + 1] == '*' -> {
                    i += 2
                    while (i + 1 < text.length && !(text[i] == '*' && text[i + 1] == '/')) i++
                    i = (i + 2).coerceAtMost(text.length)
                    out.append(' ')
                }
                c == '"' -> {
                    out.append(c)
                    i++
                    while (i < text.length) {
                        val ch = text[i++]
                        out.append(ch)
                        if (ch == '\\' && i < text.length) out.append(text[i++])
                        else if (ch == '"') break
                    }
                }
                else -> {
                    out.append(c)
                    i++
                }
            }
        }
        return out.toString()
    }

    // Streams MPS line by line so multi-GB LP/MIPLIB instances stay bounded in memory and scan quickly.
    internal fun mpsLines(
        lines: Sequence<String>,
        maxTrackedContinuousColumns: Int = MAX_TRACKED_CONTINUOUS_COLUMNS,
    ): InstanceFeatures {
        var section = ""
        var inInteger = false
        var hasInteger = false
        var hasQuadratic = false
        var lastCol = ""
        var lastIntBoundCol = ""
        var overflowed = false
        var outsideIntorgColumns = 0L
        var integerBoundColumns = 0L
        val continuousColumns = HashSet<String>()
        for (line in lines) {
            if (line.isEmpty() || line[0] == '*') continue
            if (!line[0].isWhitespace()) {
                section = firstToken(line).uppercase()
                inInteger = false
                lastCol = ""
                lastIntBoundCol = ""
                continue
            }
            when (section) {
                "COLUMNS" -> {
                    val marker = mpsIntegerMarker(line)
                    if (marker != null) {
                        inInteger = marker
                        if (marker) hasInteger = true
                    } else if (!inInteger) {
                        val col = firstToken(line)
                        if (col.isNotEmpty() && !col.startsWith('$') && col != lastCol) {
                            lastCol = col
                            if (overflowed) {
                                outsideIntorgColumns++
                            } else if (continuousColumns.add(col) &&
                                continuousColumns.size >= maxTrackedContinuousColumns
                            ) {
                                outsideIntorgColumns = continuousColumns.size.toLong()
                                continuousColumns.clear()
                                overflowed = true
                            }
                        }
                    }
                }

                "BOUNDS" -> {
                    val tokens = line.trim().split(WHITESPACE_REGEX).takeWhile { !it.startsWith('$') }
                    val kind = tokens.firstOrNull()?.uppercase()
                    if (kind in MPS_INTEGER_BOUNDS) {
                        hasInteger = true
                        val col = when {
                            kind != "BV" -> tokens.getOrNull(tokens.size - 2)
                            tokens.size == 2 -> tokens.last()
                            tokens.size == 3 -> if (
                                (!overflowed && tokens.last() in continuousColumns) ||
                                (overflowed && tokens.last().toDoubleOrNull() == null)
                            ) {
                                tokens.last()
                            } else {
                                tokens[1]
                            }
                            else -> tokens.getOrNull(tokens.size - 2)
                        }
                        if (col != null) {
                            if (overflowed) {
                                if (col != lastIntBoundCol) {
                                    lastIntBoundCol = col
                                    integerBoundColumns++
                                }
                            } else {
                                continuousColumns.remove(col)
                            }
                        }
                    }
                }

                else -> if (section in MPS_QUADRATIC_SECTIONS &&
                    firstToken(line).let { it.isNotEmpty() && !it.startsWith('$') }
                ) {
                    hasQuadratic = true
                }
            }
        }
        val logic = if (hasInteger) "MIP" else "LP"
        val structure = if (hasQuadratic) "nonlinear" else "arithmetic"
        val hasContinuous = if (overflowed) {
            outsideIntorgColumns > integerBoundColumns
        } else {
            continuousColumns.isNotEmpty()
        }
        val themes = buildSet {
            if (hasInteger) add("mip")
            if (hasQuadratic) {
                add("nonlinear-real")
            } else if (hasContinuous || isEmpty()) {
                add("linear-real")
            }
        }
        return InstanceFeatures("mps", structure, 0, 0, boolHeavy = false, logic = logic, themes = themes)
    }

    private fun mpsIntegerMarker(line: String): Boolean? {
        if (!line.contains("MARKER", ignoreCase = true)) return null
        val fields = line.trim().split(WHITESPACE_REGEX).takeWhile { !it.startsWith('$') }
        if (fields.size !in 2..3 || !fields[fields.size - 2].removeSurrounding("'").equals("MARKER", true)) return null
        return when (fields.last().removeSurrounding("'").uppercase()) {
            "INTORG" -> true
            "INTEND" -> false
            else -> null
        }
    }

    private fun firstToken(line: String): String {
        var start = 0
        while (start < line.length && line[start].isWhitespace()) start++
        var end = start
        while (end < line.length && !line[end].isWhitespace()) end++
        return if (start < end) line.substring(start, end) else ""
    }

    private fun minizinc(fmt: String, text: String): InstanceFeatures {
        val numGlobal = MZN_GLOBAL_REGEX.findAll(text).count()
        val numLinear = MZN_LINEAR_REGEX.findAll(text).count()
        val boolDecls = MZN_BOOL_DECL_REGEX.findAll(text).count()
        val intDecls = MZN_INT_DECL_REGEX.findAll(text).count()
        val boolHeavy = boolDecls > intDecls
        val structure = when {
            numGlobal > 0 -> "global"
            boolHeavy -> "pseudo-boolean"
            numLinear > 0 -> "linear"
            else -> "arithmetic"
        }
        return InstanceFeatures(fmt, structure, numGlobal, numLinear, boolHeavy)
    }

    // Streams XCSP3 line by line, scanning XML tag names with `indexOf('<')` so large tuple tables stay fast.
    private fun xcsp3Lines(lines: Sequence<String>): InstanceFeatures {
        var numGlobal = 0
        var numLinear = 0
        var boolDomains = 0
        var varDecls = 0
        var scheduling = false
        var routing = false
        var packing = false
        for (line in lines) {
            var hasVarTag = false
            var pos = line.indexOf('<')
            while (pos >= 0) {
                val start = pos + 1
                var end = start
                while (end < line.length && line[end].isLetterOrDigit()) end++
                if (end > start) {
                    val tag = line.substring(start, end)
                    if (tag in XCSP_GLOBALS) numGlobal++
                    if (tag in XCSP_SCHEDULING) scheduling = true
                    if (tag in XCSP_ROUTING) routing = true
                    if (tag in XCSP_PACKING) packing = true
                    if (tag == "sum" || tag == "intension") numLinear++
                    if (tag == "var" || tag == "array") {
                        varDecls++
                        hasVarTag = true
                    } else if (tag == "domain") {
                        hasVarTag = true
                    }
                }
                pos = line.indexOf('<', end)
            }
            if (hasVarTag && "0..1" in line) {
                boolDomains += XCSP_BOOL_DOMAIN_REGEX.findAll(line).count()
            }
        }
        val boolHeavy = boolDomains * 2 > varDecls.coerceAtLeast(1)
        val structure = when {
            numGlobal > 0 -> "global"
            numLinear > 0 -> "linear"
            else -> "arithmetic"
        }
        val themes = buildSet {
            if (scheduling) add("scheduling")
            if (routing) add("routing")
            if (packing) add("packing")
            if (numGlobal > 0 && none { it in STRUCTURED }) add("globals")
            if (isEmpty()) add("finite-cp")
        }
        return InstanceFeatures("xcsp3", structure, numGlobal, numLinear, boolHeavy, themes = themes)
    }

    private fun pseudoBoolean(fmt: String, text: String): InstanceFeatures {
        val constraints = text.lineSequence().count {
            val t = it.trim()
            t.endsWith(";") && !t.startsWith("*")
        }
        return InstanceFeatures(fmt, "pseudo-boolean", 0, constraints, boolHeavy = true)
    }

    private fun sat(fmt: String, text: String): InstanceFeatures {
        val clauses = text.lineSequence().count {
            val t = it.trim()
            t.endsWith(" 0") && !t.startsWith("c")
        }
        return InstanceFeatures(fmt, "sat", 0, clauses, boolHeavy = true)
    }

    private fun smtlib(fmt: String, text: String): InstanceFeatures {
        val logic = SMT_LOGIC_REGEX.find(text)?.groupValues?.get(1).orEmpty()
        val asserts = SMT_ASSERT_REGEX.findAll(text).count()
        return InstanceFeatures(fmt, "arithmetic", 0, asserts, boolHeavy = false, logic = logic)
    }

    // Streams LP line by line so large quadratic QPLIB files stay flat in memory.
    private fun lpLines(lines: Sequence<String>): InstanceFeatures {
        var hasIntegerSection = false
        var hasNonlinear = false
        var inGenCon = false
        var inExpression = false
        for (raw in lines) {
            val line = raw.substringBefore('\\').trim()
            if (line.isEmpty()) continue
            val tokens = line.lowercase().split(WHITESPACE_REGEX)
            val first = tokens[0]
            val second = tokens.getOrNull(1)
            val third = tokens.getOrNull(2)
            val isConstraintLine = tokens.any { it.endsWith(":") || it in LP_CONSTRAINT_OPERATORS }
            when {
                first == "general" && (second == "constraints" || second == "constraint") -> {
                    inGenCon = true
                    inExpression = false
                }
                first == "gencons" || first == "g.c." -> {
                    inGenCon = true
                    inExpression = false
                }
                first == "nonlinear" && (second == "objective" || second == "constraints") -> {
                    hasNonlinear = true
                    inGenCon = false
                    inExpression = false
                }
                first == "subject" && second == "to" -> {
                    inGenCon = false
                    inExpression = true
                }
                first == "semi" && second == "-" && third == "continuous" -> {
                    hasIntegerSection = true
                    inGenCon = false
                    inExpression = false
                }
                !isConstraintLine && first in LP_INTEGER_HEADERS -> {
                    hasIntegerSection = true
                    inGenCon = false
                    inExpression = false
                }
                first in LP_EXPRESSION_SECTIONS -> {
                    inGenCon = false
                    inExpression = true
                    if (LP_QUADRATIC_TERM_REGEX.containsMatchIn(line)) hasNonlinear = true
                }
                !isConstraintLine && first in LP_SECTION_BREAKERS -> {
                    inGenCon = false
                    inExpression = false
                }
                inGenCon && LP_NONLINEAR_OP_REGEX.containsMatchIn(line) -> hasNonlinear = true
                inExpression && LP_QUADRATIC_TERM_REGEX.containsMatchIn(line) -> hasNonlinear = true
            }
        }
        val logic = if (hasIntegerSection) "MIP" else "LP"
        val structure = if (hasNonlinear) "nonlinear" else "arithmetic"
        val themes = buildSet {
            if (logic == "MIP") add("mip")
            if (structure == "nonlinear") add("nonlinear-real") else add("linear-real")
        }
        return InstanceFeatures("lp", structure, 0, 0, boolHeavy = false, logic = logic, themes = themes)
    }

    // Reads only the 7-line ASCII header (present in both ASCII `g` and binary `b` `.nl` files).
    private fun amplNlLines(lines: Sequence<String>): InstanceFeatures {
        val header = lines.take(7).map { it.substringBefore('#').trim() }.toList()
        val nlCounts = header.getOrNull(2)?.split(WHITESPACE_REGEX)?.mapNotNull(String::toIntOrNull).orEmpty()
        val discreteCounts = header.getOrNull(6)?.split(WHITESPACE_REGEX)?.mapNotNull(String::toIntOrNull).orEmpty()
        val nonlinear = nlCounts.any { it > 0 }
        val integer = discreteCounts.any { it > 0 }
        val logic = if (integer) "MIP" else "LP"
        val structure = if (nonlinear) "nonlinear" else "arithmetic"
        val themes = buildSet {
            if (logic == "MIP") add("mip")
            if (structure == "nonlinear") add("nonlinear-real") else add("linear-real")
        }
        return InstanceFeatures("ampl_nl", structure, 0, 0, boolHeavy = false, logic = logic, themes = themes)
    }

    private fun wordAlternation(words: List<String>): Regex =
        Regex("""\b(?:${words.joinToString("|", transform = Regex::escape)})\b""")
}
