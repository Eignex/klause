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
    // An SMT-LIB `(set-logic …)` or the math-programming class (`LP`/`MIP`/`QP`/`MIQP`/`NLP`/`MINLP`); blank when
    // classified by structure.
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

    // Exact Boolean/PB: bool-sat, bool-maxsat, bool-pb.
    // Finite and float CP (MiniZinc/XCSP3): cp-finite, cp-float, cp-globals, cp-packing, cp-routing, cp-scheduling.
    // Numerical mathematical programming (MPS/LP/AMPL NL): mp-lp, mp-mip, mp-qp, mp-miqp, mp-nlp, mp-minlp.
    // Exact arithmetic and SMT theories: smt-linear-int, smt-linear-real, smt-nonlinear-int, smt-nonlinear-real,
    // smt-arrays, smt-bitvectors, smt-datatypes, smt-floating-point, smt-strings, smt-free-functions, smt-quantifiers.
    val THEMES = listOf(
        "bool-sat", "bool-maxsat", "bool-pb",
        "cp-finite", "cp-float", "cp-globals", "cp-packing", "cp-routing", "cp-scheduling",
        "mp-lp", "mp-mip", "mp-qp", "mp-miqp", "mp-nlp", "mp-minlp",
        "smt-linear-int", "smt-linear-real", "smt-nonlinear-int", "smt-nonlinear-real",
        "smt-arrays", "smt-bitvectors", "smt-datatypes", "smt-floating-point", "smt-strings",
        "smt-free-functions", "smt-quantifiers",
    )

    // `cp-globals` is for an instance with globals but none of these.
    private val STRUCTURED = setOf("cp-scheduling", "cp-routing", "cp-packing")

    private val MZN_GLOBAL_REGEX = wordAlternation(MZN_GLOBALS)
    private val MZN_SCHEDULING_REGEX = wordAlternation(MZN_SCHEDULING)
    private val MZN_ROUTING_REGEX = wordAlternation(MZN_ROUTING)
    private val MZN_PACKING_REGEX = wordAlternation(MZN_PACKING)
    private val MZN_LINEAR_REGEX = Regex("""\b(?:int|bool)_lin_(?:eq|le|ne)\b|\bsum\s*\(""")
    private val MZN_BOOL_DECL_REGEX = Regex("""\bvar\s+bool\b""")
    private val MZN_INT_DECL_REGEX = Regex("""\bvar\s+(?:int|\d|-|\{|[a-zA-Z_]+\s*\.\.)""")
    private val MZN_REAL_REGEX = Regex("""\bvar\s+(?:float\b|-?\d+\.\d+\s*\.\.)""")

    private val XCSP_BOOL_DOMAIN_REGEX = Regex("""\b0\.\.1\b""")

    private val SMT_ARITHMETIC_SUFFIXES = listOf("LIRA", "NIRA", "LIA", "LRA", "NIA", "NRA", "IDL", "RDL", "EIA")
    private val SMT_LINEAR_INT_SUFFIXES = setOf("LIA", "IDL", "LIRA")
    private val SMT_LINEAR_REAL_SUFFIXES = setOf("LRA", "RDL", "LIRA")
    private val SMT_NONLINEAR_INT_SUFFIXES = setOf("NIA", "NIRA", "EIA")
    private val SMT_NONLINEAR_REAL_SUFFIXES = setOf("NRA", "NIRA")
    private val SMT_LOGIC_REGEX = Regex("""\(set-logic\s+([A-Za-z0-9_]+)\)""")
    private val SMT_ASSERT_REGEX = Regex("""\(assert\b""")
    private val SMT_REAL_SORT_REGEX = Regex("""\bReal\b""")
    private val SMT_INT_SORT_REGEX = Regex("""\bInt\b""")
    private val SMT_BV_REGEX = Regex("""\bBitVec\b""")
    private val SMT_ARRAY_REGEX = Regex("""\bArray\b""")
    private val SMT_DT_REGEX = Regex("""\(declare-datatypes?\b""")
    private val SMT_FP_REGEX =
        Regex("""\b(?:FloatingPoint|Float16|Float32|Float64|Float128)\b|\(\s*(?:fp\.|_\s+to_fp\b)""")
    private val SMT_STRING_REGEX = Regex("""\b(?:String|RegLan)\b|\(\s*(?:str|re)\.""")
    private val SMT_QUANTIFIER_REGEX = Regex("""\(\s*(?:forall|exists)\b""")
    private val SMT_UF_DECL_REGEX = Regex("""\(\s*declare-fun\s+(?:\|[^|]*\||[^\s()]+)\s+\(\s*[^)\s]""")
    private val SMT_TRANSCENDENTAL_REGEX = Regex("""\(\s*(?:sin|cos|tan|asin|acos|atan|exp|log|sqrt|pow|\^)(?=\s|\()""")
    private val SMT_NONLINEAR_MUL_REGEX =
        Regex("""\(\s*\*\s+(?!-?\d+(?:\.\d+)?(?:\s|\)))[^\s()]+\s+(?!-?\d+(?:\.\d+)?(?:\s|\)))""")

    private val MPS_INTEGER_BOUNDS = setOf("BV", "LI", "UI", "SI")
    private val MPS_QUADRATIC_SECTIONS = setOf("QUADOBJ", "QMATRIX", "QCMATRIX", "QSECTION")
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
    private val LP_NON_QUADRATIC_POWER_REGEX = Regex("""\^\s*(?!2(?:\.0+)?(?:\s|$|\]|\)))\S""")
    private val LP_QUADRATIC_TERM_REGEX = Regex("""\[|\^|\*""")
    private val WHITESPACE_REGEX = Regex("""\s+""")

    // Deterministic features that depend only on format and collection identity, needing no source bytes.
    fun classifyDeclared(format: Format, collection: String): InstanceFeatures? = when (format) {
        Format.DIMACS -> InstanceFeatures("dimacs", "sat", 0, 0, boolHeavy = true, themes = setOf("bool-sat"))
        Format.WCNF -> InstanceFeatures("wcnf", "sat", 0, 0, boolHeavy = true, themes = setOf("bool-maxsat"))
        Format.OPB -> InstanceFeatures("opb", "pseudo-boolean", 0, 0, boolHeavy = true, themes = setOf("bool-pb"))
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
                if (MZN_REAL_REGEX.containsMatchIn(text)) add("cp-float")
                if (MZN_SCHEDULING_REGEX.containsMatchIn(text)) add("cp-scheduling")
                if (MZN_ROUTING_REGEX.containsMatchIn(text)) add("cp-routing")
                if (MZN_PACKING_REGEX.containsMatchIn(text)) add("cp-packing")
                if (features.numGlobal > 0 && none { it in STRUCTURED }) add("cp-globals")
                if (isEmpty()) add("cp-finite")
            }

            Format.SMTLIB -> {
                val declared = smtThemes(features.logic)
                if (declared.isNotEmpty()) addAll(declared) else addAll(inferSmtThemes(text))
            }

            Format.DIMACS -> add("bool-sat")

            Format.WCNF -> add("bool-maxsat")

            Format.OPB -> add("bool-pb")

            Format.JSON_SCHEMA -> {
                if (""""type":"number"""" in text || """"type": "number"""" in text) {
                    add("smt-linear-real")
                } else {
                    add("cp-finite")
                }
            }

            else -> Unit
        }
    }

    fun smtThemes(logic: String): Set<String> = buildSet {
        if (logic.isEmpty() || logic == "ALL" || logic == "QF_ALL") return@buildSet
        val quantified = !logic.startsWith("QF_")
        var rest = logic.removePrefix("QF_")
        if (rest.isEmpty() || !rest.all { it in 'A'..'Z' }) return@buildSet
        val arith = SMT_ARITHMETIC_SUFFIXES.firstOrNull(rest::endsWith)
        if (arith != null) rest = rest.removeSuffix(arith)
        if (arith in SMT_LINEAR_INT_SUFFIXES) add("smt-linear-int")
        if (arith in SMT_LINEAR_REAL_SUFFIXES) add("smt-linear-real")
        if (arith in SMT_NONLINEAR_INT_SUFFIXES) add("smt-nonlinear-int")
        if (arith in SMT_NONLINEAR_REAL_SUFFIXES) add("smt-nonlinear-real")
        var pos = 0
        while (pos < rest.length) {
            when {
                pos == 0 && rest.startsWith("AX", pos) -> {
                    add("smt-arrays")
                    pos += 2
                }
                pos == 0 && rest[pos] == 'A' -> {
                    add("smt-arrays")
                    pos += 1
                }
                rest.startsWith("UF", pos) -> {
                    add("smt-free-functions")
                    pos += 2
                }
                rest.startsWith("BV", pos) -> {
                    add("smt-bitvectors")
                    pos += 2
                }
                rest.startsWith("FP", pos) -> {
                    add("smt-floating-point")
                    pos += 2
                }
                rest.startsWith("DT", pos) -> {
                    add("smt-datatypes")
                    pos += 2
                }
                rest[pos] == 'S' -> {
                    add("smt-strings")
                    pos += 1
                }
                else -> return emptySet()
            }
        }
        if (quantified && isNotEmpty()) add("smt-quantifiers")
    }

    // Fallback for scripts declaring `(set-logic ALL)` or omitting `(set-logic …)`.
    private fun inferSmtThemes(text: String): Set<String> = buildSet {
        val code = text.lineSequence().joinToString("\n") { it.substringBefore(';') }
        val hasReal = SMT_REAL_SORT_REGEX.containsMatchIn(code)
        val hasInt = SMT_INT_SORT_REGEX.containsMatchIn(code)
        val hasNonlinear =
            SMT_TRANSCENDENTAL_REGEX.containsMatchIn(code) || SMT_NONLINEAR_MUL_REGEX.containsMatchIn(code)
        if (hasInt) {
            add(if (hasNonlinear) "smt-nonlinear-int" else "smt-linear-int")
        }
        if (hasReal) {
            add(if (hasNonlinear) "smt-nonlinear-real" else "smt-linear-real")
        }
        if (SMT_ARRAY_REGEX.containsMatchIn(code)) add("smt-arrays")
        if (SMT_BV_REGEX.containsMatchIn(code)) add("smt-bitvectors")
        if (SMT_DT_REGEX.containsMatchIn(code)) add("smt-datatypes")
        if (SMT_FP_REGEX.containsMatchIn(code)) add("smt-floating-point")
        if (SMT_STRING_REGEX.containsMatchIn(code)) add("smt-strings")
        if (SMT_UF_DECL_REGEX.containsMatchIn(code)) add("smt-free-functions")
        if (SMT_QUANTIFIER_REGEX.containsMatchIn(code)) add("smt-quantifiers")
        if (isEmpty()) add("bool-sat")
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

    // Streams MPS line by line in constant memory so multi-GB LP/MIPLIB instances scan quickly.
    internal fun mpsLines(lines: Sequence<String>): InstanceFeatures {
        var section = ""
        var hasInteger = false
        var hasQuadratic = false
        for (line in lines) {
            if (line.isEmpty() || line[0] == '*') continue
            if (!line[0].isWhitespace()) {
                section = firstToken(line).uppercase()
                continue
            }
            when (section) {
                "COLUMNS" -> if (mpsIntegerMarker(line) == true) hasInteger = true
                "BOUNDS" -> if (firstToken(line).uppercase() in MPS_INTEGER_BOUNDS) hasInteger = true
                else -> if (section in MPS_QUADRATIC_SECTIONS &&
                    firstToken(line).let { it.isNotEmpty() && !it.startsWith('$') }
                ) {
                    hasQuadratic = true
                }
            }
        }
        return mathProgramFeatures("mps", hasInteger = hasInteger, hasQuadratic = hasQuadratic, hasNonlinear = false)
    }

    private fun mathProgramFeatures(
        format: String,
        hasInteger: Boolean,
        hasQuadratic: Boolean,
        hasNonlinear: Boolean,
    ): InstanceFeatures {
        val structure = if (hasNonlinear || hasQuadratic) "nonlinear" else "arithmetic"
        val logic = when {
            hasNonlinear -> if (hasInteger) "MINLP" else "NLP"
            hasQuadratic -> if (hasInteger) "MIQP" else "QP"
            else -> if (hasInteger) "MIP" else "LP"
        }
        return InstanceFeatures(
            format = format,
            structure = structure,
            numGlobal = 0,
            numLinear = 0,
            boolHeavy = false,
            logic = logic,
            themes = setOf("mp-${logic.lowercase()}"),
        )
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
            if (scheduling) add("cp-scheduling")
            if (routing) add("cp-routing")
            if (packing) add("cp-packing")
            if (numGlobal > 0 && none { it in STRUCTURED }) add("cp-globals")
            if (isEmpty()) add("cp-finite")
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
        var hasQuadratic = false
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
                    if (LP_NON_QUADRATIC_POWER_REGEX.containsMatchIn(line)) hasNonlinear = true
                    else if (LP_QUADRATIC_TERM_REGEX.containsMatchIn(line)) hasQuadratic = true
                }
                !isConstraintLine && first in LP_SECTION_BREAKERS -> {
                    inGenCon = false
                    inExpression = false
                }
                inGenCon && LP_NONLINEAR_OP_REGEX.containsMatchIn(line) -> hasNonlinear = true
                inExpression && LP_NON_QUADRATIC_POWER_REGEX.containsMatchIn(line) -> hasNonlinear = true
                inExpression && LP_QUADRATIC_TERM_REGEX.containsMatchIn(line) -> hasQuadratic = true
            }
        }
        return mathProgramFeatures(
            "lp",
            hasInteger = hasIntegerSection,
            hasQuadratic = hasQuadratic,
            hasNonlinear = hasNonlinear,
        )
    }

    // Reads only the 7-line ASCII header (present in both ASCII `g` and binary `b` `.nl` files).
    private fun amplNlLines(lines: Sequence<String>): InstanceFeatures {
        val header = lines.take(7).map { it.substringBefore('#').trim() }.toList()
        val nlCounts = header.getOrNull(2)?.split(WHITESPACE_REGEX)?.mapNotNull(String::toIntOrNull).orEmpty()
        val discreteCounts = header.getOrNull(6)?.split(WHITESPACE_REGEX)?.mapNotNull(String::toIntOrNull).orEmpty()
        val nonlinear = nlCounts.any { it > 0 }
        val integer = discreteCounts.any { it > 0 }
        return mathProgramFeatures("ampl_nl", hasInteger = integer, hasQuadratic = false, hasNonlinear = nonlinear)
    }

    private fun wordAlternation(words: List<String>): Regex =
        Regex("""\b(?:${words.joinToString("|", transform = Regex::escape)})\b""")
}
