package com.eignex.klause.bench.metric

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.lab.LabInputs
import com.eignex.klause.bench.source.CommittedCorpusFeatures
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.bench.source.mpsFields
import com.eignex.klause.bench.source.mpsIntegerMarker
import java.io.File
import java.nio.file.Path

// Read from the raw source without compiling, so a whole-corpus pass stays flat in memory.
internal data class InstanceFeatures(
    val structure: String,
    // An SMT-LIB `(set-logic …)` or the math-programming class (`LP`/`MIP`/`QP`/`MIQP`/`NLP`/`MINLP`); blank when
    // classified by structure.
    val logic: String = "",
    val themes: Set<String> = emptySet(),
)

// Regex counts label the corpus without constructing solver models.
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
    // Constraint programming (MiniZinc/XCSP3): cp.
    // Numerical mathematical programming (MPS/LP/AMPL NL): mp-lp, mp-mip, mp-nonlinear.
    // Exact arithmetic and SMT theories: smt-linear-int, smt-linear-real, smt-nonlinear-int, smt-nonlinear-real,
    // smt-bitvectors, smt-euf, smt-floating-point, smt-strings, smt-quantifiers.
    val THEMES = listOf(
        "bool-sat", "bool-maxsat", "bool-pb",
        "cp",
        "mp-lp", "mp-mip", "mp-nonlinear",
        "smt-linear-int", "smt-linear-real", "smt-nonlinear-int", "smt-nonlinear-real",
        "smt-bitvectors", "smt-euf", "smt-floating-point", "smt-strings", "smt-quantifiers",
    )

    private val MZN_GLOBAL_REGEX = wordAlternation(MZN_GLOBALS)
    private val MZN_LINEAR_REGEX = Regex("""\b(?:int|bool)_lin_(?:eq|le|ne)\b|\bsum\s*\(""")
    private val MZN_BOOL_DECL_REGEX = Regex("""\bvar\s+bool\b""")
    private val MZN_INT_DECL_REGEX = Regex("""\bvar\s+(?:int|\d|-|\{|[a-zA-Z_]+\s*\.\.)""")

    private val SMT_ARITHMETIC_SUFFIXES = listOf("LIRA", "NIRA", "LIA", "LRA", "NIA", "NRA", "IDL", "RDL", "EIA")
    private val SMT_LINEAR_INT_SUFFIXES = setOf("LIA", "IDL", "LIRA")
    private val SMT_LINEAR_REAL_SUFFIXES = setOf("LRA", "RDL", "LIRA")
    private val SMT_NONLINEAR_INT_SUFFIXES = setOf("NIA", "NIRA", "EIA")
    private val SMT_NONLINEAR_REAL_SUFFIXES = setOf("NRA", "NIRA")
    private val SMT_ARRAY_MARKS = setOf("AX", "A")

    // The first mark that a logic name continues with wins; arrays are named before every other theory.
    private val SMT_THEORIES = listOf(
        "AX" to "smt-euf", "A" to "smt-euf", "UF" to "smt-euf", "BV" to "smt-bitvectors",
        "FP" to "smt-floating-point", "DT" to "smt-euf", "S" to "smt-strings",
    )
    private val SMT_LOGIC_REGEX = Regex("""\(set-logic\s+([A-Za-z0-9_]+)\)""")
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

    // Selection may read indexed metadata and local files, but must never trigger acquisition.
    fun classify(
        ref: ProblemRef,
        collection: String,
        declarations: MutableMap<Pair<Format, String>, InstanceFeatures>? = null,
    ): InstanceFeatures? {
        val key = ref.format to collection
        declarations?.get(key)?.let { return it }
        classifyDeclared(ref.format, collection)?.let {
            declarations?.put(key, it)
            return it
        }
        val source = ref.source
        if (source is ProblemSource.External) {
            val entry = CommittedCorpusFeatures.load(source.collection.id)?.entry(CorpusFiles.plainPath(source.relPath))
            if (entry != null) return InstanceFeatures(entry.structure, entry.logic, entry.themes)
            val file = CorpusFetcher.materialized(source.collection, source.relPath) ?: return null
            val root = File(CorpusFetcher.cacheRoot, source.collection.id)
            val includes = source.collection.includeDirs.map(root::resolve).filter(File::isDirectory)
            return runCatching { classifyFile(ref.format, file, includes) }.getOrNull()
        }
        return runCatching {
            classifyFile(ref.format, CorpusFetcher.resolve(source), CorpusFetcher.includeDirs(source))
        }.getOrNull()
    }

    fun classifyDeclared(format: Format, collection: String): InstanceFeatures? = when (format) {
        Format.DIMACS -> InstanceFeatures("sat", themes = setOf("bool-sat"))
        Format.WCNF -> InstanceFeatures("sat", themes = setOf("bool-maxsat"))
        Format.OPB -> InstanceFeatures("pseudo-boolean", themes = setOf("bool-pb"))
        Format.SMTLIB -> {
            val logic = collection.substringAfter("smtlib-", "").uppercase()
            val themes = smtThemes(logic)
            if (collection.startsWith("smtlib-") && themes.isNotEmpty()) {
                InstanceFeatures("arithmetic", logic, themes)
            } else null
        }
        else -> null
    }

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

    fun fromSource(format: Format, text: String): InstanceFeatures = when (format) {
        Format.MPS -> mpsLines(text.lineSequence())
        Format.XCSP3 -> xcsp3Lines(text.lineSequence())
        Format.LP -> lpLines(text.lineSequence())
        Format.AMPL_NL -> amplNlLines(text.lineSequence())
        Format.MINIZINC -> minizinc(stripMinizincComments(text))
        Format.SMTLIB -> {
            val logic = SMT_LOGIC_REGEX.find(text)?.groupValues?.get(1).orEmpty()
            InstanceFeatures("arithmetic", logic, smtThemes(logic).ifEmpty { inferSmtThemes(text) })
        }
        Format.JSON_SCHEMA -> {
            val real = """"type":"number"""" in text || """"type": "number"""" in text
            InstanceFeatures("arithmetic", themes = setOf(if (real) "smt-linear-real" else "cp"))
        }
        Format.OPB, Format.DIMACS, Format.WCNF -> checkNotNull(classifyDeclared(format, ""))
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
            val (mark, theme) = SMT_THEORIES.firstOrNull { (prefix, _) ->
                rest.startsWith(prefix, pos) && (pos == 0 || prefix !in SMT_ARRAY_MARKS)
            } ?: return emptySet()
            add(theme)
            pos += mark.length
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
        if (SMT_ARRAY_REGEX.containsMatchIn(code) ||
            SMT_DT_REGEX.containsMatchIn(code) ||
            SMT_UF_DECL_REGEX.containsMatchIn(code)
        ) {
            add("smt-euf")
        }
        if (SMT_BV_REGEX.containsMatchIn(code)) add("smt-bitvectors")
        if (SMT_FP_REGEX.containsMatchIn(code)) add("smt-floating-point")
        if (SMT_STRING_REGEX.containsMatchIn(code)) add("smt-strings")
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
                "COLUMNS" -> if (line.contains("MARKER", ignoreCase = true) &&
                    mpsIntegerMarker(mpsFields(line)) == true
                ) {
                    hasInteger = true
                }
                "BOUNDS" -> if (firstToken(line).uppercase() in MPS_INTEGER_BOUNDS) hasInteger = true
                else -> if (section in MPS_QUADRATIC_SECTIONS &&
                    firstToken(line).let { it.isNotEmpty() && !it.startsWith('$') }
                ) {
                    hasQuadratic = true
                }
            }
        }
        return mathProgramFeatures(hasInteger = hasInteger, hasQuadratic = hasQuadratic, hasNonlinear = false)
    }

    private fun mathProgramFeatures(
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
        val theme = when {
            hasNonlinear || hasQuadratic -> "mp-nonlinear"
            hasInteger -> "mp-mip"
            else -> "mp-lp"
        }
        return InstanceFeatures(structure, logic, setOf(theme))
    }

    private fun firstToken(line: String): String {
        var start = 0
        while (start < line.length && line[start].isWhitespace()) start++
        var end = start
        while (end < line.length && !line[end].isWhitespace()) end++
        return if (start < end) line.substring(start, end) else ""
    }

    private fun minizinc(text: String): InstanceFeatures {
        val structure = when {
            MZN_GLOBAL_REGEX.containsMatchIn(text) -> "global"
            MZN_BOOL_DECL_REGEX.findAll(text).count() > MZN_INT_DECL_REGEX.findAll(text).count() -> "pseudo-boolean"
            MZN_LINEAR_REGEX.containsMatchIn(text) -> "linear"
            else -> "arithmetic"
        }
        return InstanceFeatures(structure, themes = setOf("cp"))
    }

    // Scan tag names only, since a line can contain a large tuple table.
    private fun xcsp3Lines(lines: Sequence<String>): InstanceFeatures {
        var structure = "arithmetic"
        for (line in lines) {
            var pos = line.indexOf('<')
            while (pos >= 0) {
                val start = pos + 1
                var end = start
                while (end < line.length && line[end].isLetterOrDigit()) end++
                val tag = line.substring(start, end)
                if (tag in XCSP_GLOBALS) return InstanceFeatures("global", themes = setOf("cp"))
                if (tag == "sum" || tag == "intension") structure = "linear"
                pos = line.indexOf('<', end)
            }
        }
        return InstanceFeatures(structure, themes = setOf("cp"))
    }

    private enum class LpSection { EXPRESSION, GENERAL_CONSTRAINTS, OTHER }

    // Streams LP line by line so large quadratic QPLIB files stay flat in memory.
    private fun lpLines(lines: Sequence<String>): InstanceFeatures {
        var hasIntegerSection = false
        var hasQuadratic = false
        var hasNonlinear = false
        var section = LpSection.OTHER
        fun expression(line: String) {
            if (LP_NON_QUADRATIC_POWER_REGEX.containsMatchIn(line)) hasNonlinear = true
            else if (LP_QUADRATIC_TERM_REGEX.containsMatchIn(line)) hasQuadratic = true
        }
        for (raw in lines) {
            val line = raw.substringBefore('\\').trim()
            if (line.isEmpty()) continue
            val tokens = line.lowercase().split(WHITESPACE_REGEX)
            val first = tokens[0]
            val second = tokens.getOrNull(1)
            val third = tokens.getOrNull(2)
            val isConstraintLine = tokens.any { it.endsWith(":") || it in LP_CONSTRAINT_OPERATORS }
            when {
                (first == "general" && (second == "constraints" || second == "constraint")) ||
                    first == "gencons" || first == "g.c." -> section = LpSection.GENERAL_CONSTRAINTS
                first == "nonlinear" && (second == "objective" || second == "constraints") -> {
                    hasNonlinear = true
                    section = LpSection.OTHER
                }
                first == "subject" && second == "to" -> section = LpSection.EXPRESSION
                (first == "semi" && second == "-" && third == "continuous") ||
                    (!isConstraintLine && first in LP_INTEGER_HEADERS) -> {
                    hasIntegerSection = true
                    section = LpSection.OTHER
                }
                first in LP_EXPRESSION_SECTIONS -> {
                    section = LpSection.EXPRESSION
                    expression(line)
                }
                !isConstraintLine && first in LP_SECTION_BREAKERS -> section = LpSection.OTHER
                section == LpSection.GENERAL_CONSTRAINTS ->
                    if (LP_NONLINEAR_OP_REGEX.containsMatchIn(line)) hasNonlinear = true
                section == LpSection.EXPRESSION -> expression(line)
            }
        }
        return mathProgramFeatures(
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
        return mathProgramFeatures(hasInteger = integer, hasQuadratic = false, hasNonlinear = nonlinear)
    }

    private fun wordAlternation(words: List<String>): Regex =
        Regex("""\b(?:${words.joinToString("|", transform = Regex::escape)})\b""")
}
