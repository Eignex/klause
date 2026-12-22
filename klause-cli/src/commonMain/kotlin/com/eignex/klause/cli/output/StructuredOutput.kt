package com.eignex.klause.cli.output

import com.eignex.klause.cli.config.OutputFormat
import com.eignex.klause.cli.stats.caStatPairs
import com.eignex.klause.cli.stats.lpStatPairs
import com.eignex.klause.cli.stats.lsStatPairs
import com.eignex.klause.cli.stats.openTheoryStatPairs
import com.eignex.klause.cli.stats.portfolioStatPairs
import com.eignex.klause.cli.stats.presolveStatPairs
import com.eignex.klause.cli.stats.searchStatPairs
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.LinearSourceConclusion
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.result.LinearOptimizationResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal data class ObjectiveBoundInfo(
    val direction: String,
    val value: String,
    val strict: Boolean,
)

private data class RecordedSolution(
    val rendered: String,
    val objective: String? = null,
)

// Format-independent renderer for `--output json`, `--output human`, and `--output status`.
internal class StructuredOutput(
    private val formatName: String,
    private val outputFormat: OutputFormat,
    private val parseWitness: (String) -> ParsedWitness,
    private val enumerate: Boolean,
    private val expectStatistics: Boolean,
    private val emit: (String) -> Unit = ::println,
) : ArithmeticOutput {
    private var optimize = false
    private var verdict: Verdict? = null
    private var context = VerdictContext()
    private var latestObjective: String? = null
    private var bound: ObjectiveBoundInfo? = null
    private val recorded = mutableListOf<RecordedSolution>()
    private val allowanceStats = mutableListOf<Pair<String, String>>()
    private var collectedStats: List<Pair<String, String>>? = null
    private var emitted = false

    override fun begin(optimize: Boolean, maximize: Boolean) {
        this.optimize = optimize
    }

    override fun onVerdictContext(context: VerdictContext) {
        this.context = context
    }

    override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
        val obj = continuousObjective?.toString() ?: objective?.toString()
        recordSolution(rendered, obj)
    }

    override fun onExactSolution(rendered: String, objective: BigFraction) {
        recordSolution(rendered, formatFraction(objective))
    }

    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
        recordSolution(rendered, decimalObjectiveText(objective))
        return true
    }

    override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
        rendered?.let { recordSolution(it, null) }
        if (result is QuadraticOptimizationResult.UnattainedLimit) {
            val direction = if (result.sense == ObjectiveSense.MINIMIZE) "lower" else "upper"
            val value = arithmeticObjectiveText(SourceValue.Algebraic(result.bound.value))
            bound = ObjectiveBoundInfo(direction, value, result.bound.strict)
        }
    }

    override fun onLinearResult(result: LinearOptimizationResult) {
        val claim = result.terminal?.claim as? SourceClaim.Limit ?: return
        val sense = result.scope.objective?.sense ?: return
        val direction = if (sense == ObjectiveSense.MINIMIZE) "lower" else "upper"
        bound = ObjectiveBoundInfo(direction, arithmeticObjectiveText(claim.value), strict = true)
    }

    override fun onLinearSourceResult(result: SourceExecutionResult) {
        val source = result.linearSource ?: return
        if (source.conclusion == LinearSourceConclusion.OPTIMAL) {
            source.gapBound?.let { gap ->
                val direction = if (source.source.objective?.sense == ObjectiveSense.MAXIMIZE) "upper" else "lower"
                bound = ObjectiveBoundInfo(direction, formatFraction(gap), strict = false)
            }
        }
    }

    // Structured modes suppress raw `%%%klause-arm:` stdout lines.
    override fun onImprovement(arm: String, objective: Long, continuousObjective: Double?, elapsedMs: Long) = Unit

    override fun onImprovement(arm: String, objective: BigFraction, elapsedMs: Long) = Unit

    override fun onComplete(verdict: Verdict) {
        this.verdict = verdict
        if (!expectStatistics) flushFinal()
    }

    override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {
        allowanceStats += pairs
    }

    override fun onStatistics(stats: SolveStats, solveTimeMs: Long, solutions: Long) {
        collectedStats = buildList {
            add("solveTime" to (solveTimeMs / 1000.0).toString())
            add("solutions" to solutions.toString())
            addAll(allowanceStats)
            addAll(presolveStatPairs(stats))
            if (stats.run.backend.isNotEmpty()) {
                addAll(searchStatPairs(stats))
                addAll(caStatPairs(stats))
                addAll(openTheoryStatPairs(stats, solveTimeMs))
            }
            addAll(lpStatPairs(stats))
            addAll(lsStatPairs(stats, solveTimeMs))
            addAll(portfolioStatPairs(stats))
        }
        flushFinal()
    }

    fun flushFinal() {
        if (emitted) return
        val finalVerdict = verdict ?: return
        emitted = true
        val text = when (outputFormat) {
            OutputFormat.JSON -> renderJson(finalVerdict)
            OutputFormat.HUMAN -> renderHuman(finalVerdict)
            OutputFormat.STATUS -> renderStatus(finalVerdict)
            OutputFormat.AUTO -> error("StructuredOutput does not handle OutputFormat.AUTO")
        }
        emit(text)
    }

    private fun recordSolution(rendered: String, objective: String?) {
        if (objective != null) latestObjective = objective
        if (enumerate && !optimize) {
            recorded += RecordedSolution(rendered, objective)
        } else {
            recorded.clear()
            recorded += RecordedSolution(rendered, objective)
        }
    }

    private fun reasonFor(finalVerdict: Verdict): String? = when (finalVerdict) {
        Verdict.UNKNOWN -> context.softVerdictCause()
        Verdict.BEST_FOUND -> context.terminationReason?.let { context.softVerdictCause() }
        else -> null
    }

    private fun renderStatus(finalVerdict: Verdict): String = buildString {
        appendLine("status: ${finalVerdict.label()}")
        latestObjective?.let { appendLine("objective: $it") }
        bound?.let { appendLine("bound: ${it.humanComparison()}") }
        reasonFor(finalVerdict)?.let { appendLine("reason: $it") }
        appendHumanStats(collectedStats)
    }.trimEnd()

    private fun renderHuman(finalVerdict: Verdict): String = buildString {
        val multi = enumerate && !optimize && recorded.size > 1
        val suffix = if (multi) " (${recorded.size} solutions)" else ""
        appendLine("status: ${finalVerdict.label()}$suffix")
        latestObjective?.let { appendLine("objective: $it") }
        bound?.let { appendLine("bound: ${it.humanComparison()}") }
        reasonFor(finalVerdict)?.let { appendLine("reason: $it") }
        if (finalVerdict in FEASIBLE_VERDICTS && recorded.isNotEmpty()) {
            if (multi) {
                for ((index, sol) in recorded.withIndex()) {
                    appendLine()
                    appendLine("solution ${index + 1}:")
                    appendParsedWitness(parseWitness(sol.rendered), indent = "  ")
                }
            } else {
                appendParsedWitness(parseWitness(recorded.last().rendered), indent = "")
            }
        }
        appendHumanStats(collectedStats)
    }.trimEnd()

    private fun StringBuilder.appendParsedWitness(parsed: ParsedWitness, indent: String) {
        for ((name, value) in parsed.assignments) {
            appendLine("$indent$name = ${value.formatHuman()}")
        }
        parsed.rawText?.let { raw ->
            for (line in raw.lines()) appendLine("$indent$line")
        }
    }

    private fun StringBuilder.appendHumanStats(stats: List<Pair<String, String>>?) {
        if (stats.isNullOrEmpty()) return
        appendLine("stats:")
        for ((key, value) in stats) {
            val formatted = if (key == "solveTime") "${value}s" else value
            appendLine("  $key: $formatted")
        }
    }

    private fun renderJson(finalVerdict: Verdict): String {
        val fields = mutableListOf<Pair<String, String>>()
        fields += "format" to jsonString(formatName)
        fields += "status" to jsonString(finalVerdict.label())
        latestObjective?.let { fields += "objective" to jsonScalar(it) }
        bound?.let { b ->
            fields += "objectiveBound" to jsonObject(
                listOf(
                    "direction" to jsonString(b.direction),
                    "value" to jsonScalar(b.value),
                    "strict" to b.strict.toString(),
                ),
                indent = 2,
            )
        }
        reasonFor(finalVerdict)?.let { fields += "reason" to jsonString(it) }
        if (finalVerdict in FEASIBLE_VERDICTS && recorded.isNotEmpty()) {
            if (enumerate && !optimize) {
                val items = recorded.map { sol ->
                    val parsed = parseWitness(sol.rendered)
                    val entryFields = mutableListOf<Pair<String, String>>()
                    if (parsed.assignments.isNotEmpty()) {
                        entryFields += "assignment" to jsonAssignment(parsed.assignments, indent = 6)
                    }
                    parsed.rawText?.let { entryFields += "output" to jsonString(it) }
                    jsonObject(entryFields, indent = 4)
                }
                fields += "solutions" to jsonArray(items, indent = 2)
            } else {
                val parsed = parseWitness(recorded.last().rendered)
                if (parsed.assignments.isNotEmpty()) {
                    fields += "assignment" to jsonAssignment(parsed.assignments, indent = 2)
                }
                parsed.rawText?.let { fields += "output" to jsonString(it) }
            }
        }
        collectedStats?.let { stats ->
            val statFields = stats.map { (k, v) -> k to jsonScalar(v) }
            fields += "statistics" to jsonObject(statFields, indent = 2)
        }
        return jsonObject(fields, indent = 0)
    }

    private companion object {
        val FEASIBLE_VERDICTS =
            setOf(Verdict.SATISFIABLE, Verdict.OPTIMAL, Verdict.BEST_FOUND, Verdict.UNBOUNDED)
    }
}

private fun Verdict.label(): String = when (this) {
    Verdict.SATISFIABLE -> "satisfiable"
    Verdict.OPTIMAL -> "optimal"
    Verdict.BEST_FOUND -> "best-found"
    Verdict.UNBOUNDED -> "unbounded"
    Verdict.UNSATISFIABLE -> "unsatisfiable"
    Verdict.UNKNOWN -> "unknown"
}

private fun ObjectiveBoundInfo.humanComparison(): String {
    val op = when {
        direction == "lower" && strict -> ">"
        direction == "lower" -> ">="
        strict -> "<"
        else -> "<="
    }
    return "$op $value"
}

internal fun decimalObjectiveText(objective: SourceValue): String = when (objective) {
    is SourceValue.Rational -> formatFraction(objective.value)
    is SourceValue.Algebraic -> objective.value.rational?.let(::formatFraction) ?: arithmeticObjectiveText(objective)
    is SourceValue.Extension -> arithmeticObjectiveText(objective)
}

// Terminating rationals within 64 decimal places print as decimals, others as fractions.
internal fun formatFraction(value: BigFraction): String {
    val negative = value.signum() < 0
    val magnitude = if (negative) -value.num else value.num
    val whole = magnitude / value.den
    var remainder = magnitude % value.den
    if (remainder == BIG_ZERO) return "${if (negative) "-" else ""}$whole"
    val fractional = StringBuilder()
    repeat(64) {
        remainder *= bigIntOf(10L)
        fractional.append(remainder / value.den)
        remainder %= value.den
        if (remainder == BIG_ZERO) {
            return "${if (negative) "-" else ""}$whole.$fractional"
        }
    }
    return value.toString()
}

private fun jsonAssignment(assignments: List<Pair<String, WitnessValue>>, indent: Int): String =
    jsonObject(assignments.map { (k, v) -> k to jsonWitnessValue(v) }, indent)

private fun jsonWitnessValue(value: WitnessValue): String = when (value) {
    is WitnessValue.Bool -> value.value.toString()
    is WitnessValue.IntVal -> value.value.toString()
    is WitnessValue.Number -> jsonScalar(value.raw)
    is WitnessValue.Text -> jsonString(value.value)
    is WitnessValue.ArrayVal -> value.elements.joinToString(prefix = "[", postfix = "]") { jsonWitnessValue(it) }
}

private fun jsonObject(fields: List<Pair<String, String>>, indent: Int): String {
    if (fields.isEmpty()) return "{}"
    val inner = " ".repeat(indent + 2)
    val outer = " ".repeat(indent)
    return buildString {
        appendLine("{")
        fields.forEachIndexed { index, (key, value) ->
            append(inner).append(jsonString(key)).append(": ").append(value)
            if (index + 1 < fields.size) append(',')
            appendLine()
        }
        append(outer).append('}')
    }
}

private fun jsonArray(items: List<String>, indent: Int): String {
    if (items.isEmpty()) return "[]"
    val inner = " ".repeat(indent + 2)
    val outer = " ".repeat(indent)
    return buildString {
        appendLine("[")
        items.forEachIndexed { index, item ->
            append(inner).append(item)
            if (index + 1 < items.size) append(',')
            appendLine()
        }
        append(outer).append(']')
    }
}

private fun jsonScalar(raw: String): String = when {
    raw == "true" || raw == "false" -> raw
    JSON_NUMBER.matches(raw) -> raw
    else -> jsonString(raw)
}

internal fun jsonString(value: String): String = buildString(value.length + 2) {
    append('"')
    for (ch in value) {
        when (ch) {
            '\\' -> append("\\\\")
            '"' -> append("\\\"")
            '\b' -> append("\\b")
            '\u000C' -> append("\\f")
            '\n' -> append("\\n")
            '\r' -> append("\\r")
            '\t' -> append("\\t")
            else -> if (ch.code < 0x20) {
                append("\\u").append(ch.code.toString(16).padStart(4, '0'))
            } else {
                append(ch)
            }
        }
    }
    append('"')
}

private val JSON_NUMBER = Regex("-?(0|[1-9][0-9]*)(\\.[0-9]+)?([eE][+-]?[0-9]+)?")
