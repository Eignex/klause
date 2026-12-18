package com.eignex.klause.cli.output

internal sealed interface WitnessValue {
    data class Bool(val value: Boolean) : WitnessValue
    data class IntVal(val value: Long) : WitnessValue
    data class Number(val raw: String) : WitnessValue
    data class Text(val value: String) : WitnessValue
    data class ArrayVal(val elements: List<WitnessValue>) : WitnessValue
}

internal data class ParsedWitness(
    val assignments: List<Pair<String, WitnessValue>> = emptyList(),
    val rawText: String? = null,
)

internal fun WitnessValue.formatHuman(): String = when (this) {
    is WitnessValue.Bool -> value.toString()
    is WitnessValue.IntVal -> value.toString()
    is WitnessValue.Number -> raw
    is WitnessValue.Text -> value
    is WitnessValue.ArrayVal -> elements.joinToString(prefix = "[", postfix = "]") { it.formatHuman() }
}

internal fun parseDimacsWitness(rendered: String): ParsedWitness {
    val assignments = mutableListOf<Pair<String, WitnessValue>>()
    for (token in rendered.trim().split(Regex("\\s+"))) {
        if (token == "v" || token == "0" || token.isEmpty()) continue
        val lit = token.toLongOrNull() ?: continue
        val variable = if (lit < 0) (-lit).toString() else lit.toString()
        assignments += variable to WitnessValue.Bool(lit > 0)
    }
    return ParsedWitness(assignments)
}

internal fun parseOpbWitness(rendered: String): ParsedWitness {
    val assignments = mutableListOf<Pair<String, WitnessValue>>()
    for (token in rendered.trim().split(Regex("\\s+"))) {
        if (token == "v" || token.isEmpty()) continue
        val negative = token.startsWith("-")
        val name = if (negative) token.substring(1) else token
        assignments += name to WitnessValue.Bool(!negative)
    }
    return ParsedWitness(assignments)
}

internal fun parseWcnfWitness(rendered: String): ParsedWitness {
    val bits = rendered.trim().removePrefix("v").trim()
    val assignments = ArrayList<Pair<String, WitnessValue>>(bits.length)
    for (i in bits.indices) {
        val ch = bits[i]
        if (ch == '0' || ch == '1') {
            assignments += (i + 1).toString() to WitnessValue.Bool(ch == '1')
        }
    }
    return ParsedWitness(assignments)
}

internal fun parseXcspWitness(rendered: String): ParsedWitness {
    val listMatch = Regex("<list>(.*?)</list>").find(rendered)
    val valuesMatch = Regex("<values>(.*?)</values>").find(rendered)
    if (listMatch == null || valuesMatch == null) return ParsedWitness(rawText = rendered.trim())
    val names = listMatch.groupValues[1].trim().split(Regex("\\s+")).filter { it.isNotEmpty() }
    val values = valuesMatch.groupValues[1].trim().split(Regex("\\s+")).filter { it.isNotEmpty() }
    if (names.size != values.size) return ParsedWitness(rawText = rendered.trim())
    val assignments = names.indices.map { i -> names[i] to parseScalarValue(values[i]) }
    return ParsedWitness(assignments)
}

internal fun parseKeyValueWitness(rendered: String): ParsedWitness {
    val assignments = mutableListOf<Pair<String, WitnessValue>>()
    for (token in rendered.trim().split(Regex("\\s+"))) {
        if (token == "v" || token.isEmpty()) continue
        val eq = token.indexOf('=')
        if (eq <= 0) continue
        val name = token.substring(0, eq)
        val raw = token.substring(eq + 1)
        assignments += name to parseScalarValue(raw)
    }
    return ParsedWitness(assignments)
}

internal fun parseFlatZincWitness(rendered: String): ParsedWitness {
    val assignments = mutableListOf<Pair<String, WitnessValue>>()
    val customLines = mutableListOf<String>()
    for (rawLine in rendered.lines()) {
        val line = rawLine.trim()
        if (line.isEmpty() || line == "----------" || line.startsWith("%")) continue
        val eq = line.indexOf(" = ")
        if (eq > 0 && line.endsWith(";")) {
            val name = line.substring(0, eq).trim()
            val rhs = line.substring(eq + 3, line.length - 1).trim()
            assignments += name to parseFlatZincValue(rhs)
        } else {
            customLines += rawLine
        }
    }
    if (customLines.isNotEmpty() && assignments.isEmpty()) {
        return ParsedWitness(rawText = customLines.joinToString("\n").trimEnd())
    }
    return ParsedWitness(assignments, rawText = customLines.takeIf { it.isNotEmpty() }?.joinToString("\n"))
}

private fun parseFlatZincValue(raw: String): WitnessValue {
    if (raw.startsWith("array") && raw.endsWith(")")) {
        val bracketStart = raw.indexOf('[')
        val bracketEnd = raw.lastIndexOf(']')
        if (bracketStart >= 0 && bracketEnd > bracketStart) {
            return parseFlatZincArray(raw.substring(bracketStart + 1, bracketEnd))
        }
    }
    if (raw.startsWith("[") && raw.endsWith("]")) {
        return parseFlatZincArray(raw.substring(1, raw.length - 1))
    }
    return parseScalarValue(raw)
}

private fun parseFlatZincArray(inner: String): WitnessValue.ArrayVal {
    val trimmed = inner.trim()
    if (trimmed.isEmpty()) return WitnessValue.ArrayVal(emptyList())
    val elements = splitTopLevelCommas(trimmed).map { parseFlatZincValue(it.trim()) }
    return WitnessValue.ArrayVal(elements)
}

private fun splitTopLevelCommas(text: String): List<String> {
    val parts = mutableListOf<String>()
    val current = StringBuilder()
    var depth = 0
    for (ch in text) {
        when (ch) {
            '[', '{', '(' -> {
                depth++
                current.append(ch)
            }
            ']', '}', ')' -> {
                depth--
                current.append(ch)
            }
            ',' if depth == 0 -> {
                parts += current.toString()
                current.clear()
            }
            else -> current.append(ch)
        }
    }
    if (current.isNotEmpty()) parts += current.toString()
    return parts
}

private fun parseScalarValue(raw: String): WitnessValue = when {
    raw == "true" -> WitnessValue.Bool(true)
    raw == "false" -> WitnessValue.Bool(false)
    raw.toLongOrNull() != null -> WitnessValue.IntVal(raw.toLong())
    NUMERIC_LITERAL.matches(raw) -> WitnessValue.Number(raw)
    else -> WitnessValue.Text(raw)
}

private val NUMERIC_LITERAL = Regex("-?(0|[1-9][0-9]*)(\\.[0-9]+)?([eE][+-]?[0-9]+)?")
