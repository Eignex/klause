package com.eignex.klause.formats.minizinc

import com.eignex.klause.formats.MAX_REPRESENTABLE_DECIMAL_SCALE
import com.eignex.klause.formats.decimalPower
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.TWO_POW_63
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.coroutines.cancellation.CancellationException
import kotlin.math.abs

internal fun ExecutionControl.pollOzn() {
    if (this()) throw CancellationException(".ozn evaluation interrupted")
}

internal fun checkOznWork(units: Long, cancellation: ExecutionControl) {
    if (units > 0L && cancellation.stoppedAfter(units)) {
        throw CancellationException(".ozn evaluation interrupted")
    }
}

internal fun checkMaterializationSize(size: Long, cancellation: ExecutionControl, charge: Long = size) {
    if (size > Int.MAX_VALUE) {
        throw OznParseException(".ozn materialization exceeds supported size")
    }
    checkOznWork(charge, cancellation)
}

internal fun materializeRange(
    range: OznValue.RangeV,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<Long> {
    val size = range.size
    checkMaterializationSize(size.toLong(), cancellation)
    return List(size) { range.lo + it }
}

internal fun formatShowCall(
    name: String,
    args: List<OznValue>,
    cancellation: ExecutionControl,
): String {
    fun requireArity(expected: Int) {
        if (args.size != expected) {
            throw OznParseException("$name: expected $expected argument(s), got ${args.size}")
        }
    }

    fun single(): OznValue {
        requireArity(1)
        return args[0]
    }

    fun elements(index: Int): List<OznValue> {
        val list = (unwrapOpt(args[index]) as OznValue.ArrayV).elements
        checkOznWork(list.size.toLong(), cancellation)
        return list
    }

    return when (name) {
        "show" -> stringifyForShow(single(), cancellation)
        "showJSON", "show_json" -> renderValue(single(), cancellation, json = true)
        "showDzn", "show_dzn" -> stringifyDzn(single(), cancellation)
        "showDznId" -> formatDznId(requireString(name, single()))
        "show2dDzn" -> stringify2dDzn(requireArray(name, single(), 2), cancellation)
        "show2d" -> renderArray(requireArray(name, args[0], 2), cancellation)
        "show3d" -> renderArray(requireArray(name, args[0], 3), cancellation)
        "showInt", "show_int" -> {
            requireArity(2)
            justifyText(requireInt(name, args[1]).toString(), requireInt(name, args[0]), cancellation)
        }
        "showFloat", "show_float" -> {
            requireArity(3)
            formatFloat(requireInt(name, args[0]), requireInt(name, args[1]), requireFloat(name, args[2]), cancellation)
        }
        "format", "format_justify_string" -> formatGeneral(name, args, cancellation)
        "show_indexed" -> {
            requireArity(2)
            formatShowIndexed(args[0], args[1], cancellation)
        }
        "show2d_indexed" -> {
            requireArity(3)
            formatShow2dIndexed(args[0], args[1], args[2], cancellation)
        }
        "concat" -> elements(0).joinToString("") { (unwrapOpt(it) as OznValue.StringV).value }
        "join" -> {
            val sep = (unwrapOpt(args[0]) as OznValue.StringV).value
            elements(1).joinToString(sep) { stringifyForShow(it, cancellation) }
        }
        else -> throw OznParseException("unknown formatting function `$name` in .ozn output")
    }
}

private fun formatGeneral(name: String, args: List<OznValue>, cancellation: ExecutionControl): String {
    val stringOnly = name == "format_justify_string"
    if (args.size == 1 && !stringOnly) return stringifyForShow(args[0], cancellation)
    if (args.size == 2) {
        val text = if (stringOnly) requireString(name, args[1]) else stringifyForShow(args[1], cancellation)
        return justifyText(text, requireInt(name, args[0]), cancellation)
    }
    if (args.size != 3) {
        val expected = if (stringOnly) "2 or 3" else "1 to 3"
        throw OznParseException("$name: expected $expected arguments, got ${args.size}")
    }
    val width = requireInt(name, args[0])
    val precision = requireInt(name, args[1])
    if (stringOnly) return formatTruncatedString(width, precision, requireString(name, args[2]), cancellation)
    return when (val value = unwrapOpt(args[2])) {
        is OznValue.FloatV -> formatFloat(width, precision, value.value, cancellation)
        is OznValue.IntV -> {
            if (precision < 0L) throw OznParseException("format: negative precision $precision")
            justifyText(value.value.toString(), width, cancellation)
        }
        else -> formatTruncatedString(width, precision, stringifyForShow(value, cancellation), cancellation)
    }
}

private fun requireString(name: String, value: OznValue): String =
    (unwrapOpt(value) as? OznValue.StringV)?.value ?: throw OznParseException("$name: expected string, got $value")

private fun formatTruncatedString(
    width: Long,
    precision: Long,
    text: String,
    cancellation: ExecutionControl,
): String {
    if (precision < 0L) throw OznParseException("format: negative precision $precision")
    val limit = minOf(precision, text.length.toLong()).toInt()
    return justifyText(text.substring(0, limit), width, cancellation)
}

private fun requireInt(name: String, value: OznValue): Long =
    (unwrapOpt(value) as? OznValue.IntV)?.value ?: throw OznParseException("$name: expected integer, got $value")

private fun requireFloat(name: String, value: OznValue): Double = when (val raw = unwrapOpt(value)) {
    is OznValue.FloatV -> raw.value
    is OznValue.IntV -> raw.value.toDouble()
    else -> throw OznParseException("$name: expected float, got $value")
}

private fun justifyText(text: String, width: Long, cancellation: ExecutionControl): String {
    val target = abs(width)
    if (target !in 0L..Int.MAX_VALUE.toLong()) {
        throw OznParseException(".ozn formatting width exceeds supported size")
    }
    val pad = target.toInt() - text.length
    if (pad <= 0) return text
    checkOznWork(pad.toLong(), cancellation)
    val spaces = " ".repeat(pad)
    return if (width >= 0L) spaces + text else text + spaces
}

private fun formatFloat(width: Long, precision: Long, value: Double, cancellation: ExecutionControl): String {
    if (precision < 0L) throw OznParseException("show_float: negative precision $precision")
    if (precision > MAX_REPRESENTABLE_DECIMAL_SCALE.toLong()) {
        throw OznParseException("show_float: precision $precision exceeds supported limit")
    }
    val body = when {
        value.isNaN() -> "nan"
        value == Double.POSITIVE_INFINITY -> "inf"
        value == Double.NEGATIVE_INFINITY -> "-inf"
        else -> formatFiniteFloat(value, precision.toInt(), cancellation)
    }
    return justifyText(body, width, cancellation)
}

private fun formatFiniteFloat(value: Double, precision: Int, cancellation: ExecutionControl): String {
    val negative = value < 0.0 || (value == 0.0 && value.toRawBits() < 0L)
    val fraction = requireNotNull(BigFraction.ofDouble(abs(value)))
    val power = decimalPower(precision) { checkOznWork(it, cancellation) }
    checkOznWork(precision.toLong(), cancellation)
    val scaledNum = fraction.num * power
    var quotient = scaledNum / fraction.den
    val remainder = scaledNum % fraction.den
    val cmp = (remainder shl 1).compareTo(fraction.den)
    if (cmp > 0 || (cmp == 0 && (quotient % BIG_TWO) != BIG_ZERO)) {
        quotient += BIG_ONE
    }
    val raw = quotient.toString()
    val sign = if (negative) "-" else ""
    if (precision == 0) return sign + raw
    val padded = if (raw.length <= precision) "0".repeat(precision + 1 - raw.length) + raw else raw
    val split = padded.length - precision
    return "$sign${padded.substring(0, split)}.${padded.substring(split)}"
}

internal fun stringifyForShow(v: OznValue, cancellation: ExecutionControl = ExecutionControl.Never): String =
    renderValue(v, cancellation, json = false)

private fun renderValue(v: OznValue, cancellation: ExecutionControl, json: Boolean): String {
    cancellation.pollOzn()
    return when (v) {
        is OznValue.IntV -> v.value.toString()
        is OznValue.BoolV -> v.value.toString()
        is OznValue.FloatV -> {
            if (json && !v.value.isFinite()) throw OznParseException("showJSON: non-finite float ${v.value}")
            stringifyFloatForShow(v.value)
        }
        is OznValue.StringV -> if (json) quoteJsonString(v.value) else v.value
        OznValue.AbsentV -> if (json) "null" else "<>"
        is OznValue.OptV -> renderValue(v.value, cancellation, json)
        is OznValue.RangeV -> when {
            !json -> "${v.lo}..${v.hi}"
            v.lo > v.hi -> "{\"set\": []}"
            v.lo == v.hi -> "{\"set\": [${v.lo}]}"
            else -> "{\"set\": [[${v.lo}, ${v.hi}]]}"
        }
        is OznValue.SetV -> if (json) {
            stringifyJsonSet(v.values, cancellation)
        } else {
            checkOznWork(v.values.size.toLong(), cancellation)
            v.values.joinToString(", ", "{", "}")
        }
        is OznValue.ArrayV -> if (json) stringifyJsonArray(v, cancellation) else renderArray(v, cancellation)
    }
}

private fun renderArray(a: OznValue.ArrayV, cancellation: ExecutionControl): String = if (a.axes.size == 2) {
    render2dGrid(a, cancellation) { stringifyForShow(it, cancellation) }
} else {
    renderList(a, cancellation) { stringifyForShow(it, cancellation) }
}

private fun stringifyFloatForShow(value: Double): String {
    if (value >= Long.MIN_VALUE.toDouble() && value < TWO_POW_63 && value == value.toLong().toDouble()) {
        return "${value.toLong()}.0"
    }
    return value.toString()
}

private fun requireArray(name: String, v: OznValue, rank: Int): OznValue.ArrayV =
    (unwrapOpt(v) as? OznValue.ArrayV)?.takeIf { it.axes.size == rank }
        ?: throw OznParseException("$name: expected ${rank}D array, got $v")

private fun renderList(a: OznValue.ArrayV, cancellation: ExecutionControl, render: (OznValue) -> String): String {
    checkOznWork(a.elements.size.toLong(), cancellation)
    return a.elements.joinToString(", ", "[", "]", transform = render)
}

// Render a value in top-level `output [...]` context.
internal fun stringifyForOutput(
    v: OznValue,
    cancellation: ExecutionControl = ExecutionControl.Never,
): String = when (v) {
    is OznValue.OptV -> stringifyForOutput(v.value, cancellation)
    is OznValue.StringV -> v.value
    is OznValue.ArrayV -> if (v.axes.size == 1) {
        checkOznWork(v.elements.size.toLong(), cancellation)
        v.elements.joinToString("") { stringifyForOutput(it, cancellation) }
    } else {
        stringifyForShow(v, cancellation)
    }
    else -> stringifyForShow(v, cancellation)
}

private fun stringifyJsonSet(raw: LongArray, cancellation: ExecutionControl): String {
    if (raw.isEmpty()) return "{\"set\": []}"
    checkOznWork(raw.size.toLong(), cancellation)
    val sorted = raw.distinct().sorted()
    val sb = StringBuilder("{\"set\": [")
    var idx = 0
    while (idx < sorted.size) {
        if (idx > 0) sb.append(", ")
        val start = sorted[idx]
        var end = start
        while (idx + 1 < sorted.size && sorted[idx + 1] == end + 1L) {
            idx++
            end = sorted[idx]
        }
        if (start == end) sb.append(start) else sb.append('[').append(start).append(", ").append(end).append(']')
        idx++
    }
    sb.append("]}")
    return sb.toString()
}

private fun stringifyJsonArray(a: OznValue.ArrayV, cancellation: ExecutionControl): String {
    val axes = a.axes
    var nodes = 1L
    for (axis in axes) {
        val size = axis.size.toLong()
        if (size == 0L) break
        nodes = mulExact(nodes, size)
        if (nodes > Int.MAX_VALUE) {
            throw OznParseException(".ozn materialization exceeds supported size")
        }
    }
    checkOznWork(nodes, cancellation)

    fun StringBuilder.render(dim: Int, offset: Int) {
        cancellation.pollOzn()
        val count = axes[dim].size
        var stride = 1L
        for (d in dim + 1 until axes.size) stride *= axes[d].size.toLong()
        append('[')
        for (i in 0 until count) {
            if (i > 0) append(", ")
            if (dim == axes.lastIndex) {
                append(renderValue(a.elements[offset + i], cancellation, json = true))
            } else {
                render(dim + 1, offset + (i * stride).toInt())
            }
        }
        append(']')
    }
    return buildString { render(0, 0) }
}

private inline fun quoteString(text: String, appendOther: StringBuilder.(Char) -> Unit): String =
    buildString(text.length + 2) {
        append('"')
        for (ch in text) {
            when (ch) {
                '"' -> append("\\\"")
                '\\' -> append("\\\\")
                '\n' -> append("\\n")
                '\r' -> append("\\r")
                '\t' -> append("\\t")
                else -> appendOther(ch)
            }
        }
        append('"')
    }

private fun quoteJsonString(text: String): String = quoteString(text) { ch ->
    when {
        ch == '\b' -> append("\\b")
        ch == '\u000C' -> append("\\f")
        ch.code < CONTROL_CHAR_LIMIT ->
            append("\\u").append(ch.code.toString(HEX_RADIX).padStart(UNICODE_HEX_DIGITS, '0'))
        else -> append(ch)
    }
}

private fun stringifyDzn(v: OznValue, cancellation: ExecutionControl): String {
    cancellation.pollOzn()
    return when (v) {
        is OznValue.StringV -> quoteDznString(v.value)

        OznValue.AbsentV -> "<>"

        is OznValue.OptV -> stringifyDzn(v.value, cancellation)

        is OznValue.ArrayV -> {
            val body = renderList(v, cancellation) { stringifyDzn(it, cancellation) }
            val axis = v.axes.singleOrNull()
            if (v.elements.isNotEmpty() && axis?.lo == 1L && axis.hi == v.elements.size.toLong()) {
                body
            } else {
                val axisText = v.axes.joinToString(", ") { "${it.lo}..${it.hi}" }
                "array${v.axes.size}d($axisText, $body)"
            }
        }

        else -> stringifyForShow(v, cancellation)
    }
}

private fun stringify2dDzn(a: OznValue.ArrayV, cancellation: ExecutionControl): String {
    val oneBased = a.axes[0].lo == 1L && a.axes[1].lo == 1L
    return if (oneBased) {
        render2dGrid(a, cancellation) { stringifyDzn(it, cancellation) }
    } else {
        stringifyDzn(a, cancellation)
    }
}

private fun render2dGrid(
    a: OznValue.ArrayV,
    cancellation: ExecutionControl,
    renderElem: (OznValue) -> String,
): String {
    val rows = a.axes[0].size
    val cols = a.axes[1].size
    val minChars = rows.toLong() + 3L
    if (minChars > Int.MAX_VALUE) {
        throw OznParseException(".ozn materialization exceeds supported size")
    }
    checkOznWork(maxOf(rows.toLong(), rows.toLong() * cols.toLong()), cancellation)
    val sb = StringBuilder("[|")
    for (i in 0 until rows) {
        cancellation.pollOzn()
        for (j in 0 until cols) {
            sb.append(renderElem(a.elements[i * cols + j]))
            if (j < cols - 1) sb.append(", ")
        }
        sb.append("|")
    }
    sb.append("]")
    return sb.toString()
}

// DZN strings leave the other control characters as they are.
private fun quoteDznString(text: String): String = quoteString(text) { append(it) }

private fun formatDznId(name: String): String {
    if (isPlainDznIdentifier(name)) return name
    return buildString(name.length + 2) {
        append('\'')
        for (ch in name) {
            when (ch) {
                '\'' -> append("\\'")
                '\\' -> append("\\\\")
                else -> append(ch)
            }
        }
        append('\'')
    }
}

private fun isPlainDznIdentifier(name: String): Boolean {
    if (name.isEmpty() || name in DZN_RESERVED_KEYWORDS) return false
    val first = name[0]
    if (first !in 'A'..'Z' && first !in 'a'..'z' && first != '_') return false
    for (i in 1 until name.length) {
        val ch = name[i]
        if (ch !in 'A'..'Z' && ch !in 'a'..'z' && ch !in '0'..'9' && ch != '_') return false
    }
    return true
}

private fun requireStringArray(name: String, value: OznValue, dimensions: Int): Pair<OznValue.ArrayV, List<String>> {
    val array = (unwrapOpt(value) as? OznValue.ArrayV)?.takeIf { it.axes.size == dimensions }
        ?: throw OznParseException("$name: expected ${dimensions}D string array, got $value")
    return array to array.elements.map { requireString(name, it) }
}

private fun formatShowIndexed(idxVal: OznValue, xVal: OznValue, cancellation: ExecutionControl): String {
    val (_, idx) = requireStringArray("show_indexed", idxVal, 1)
    val (_, x) = requireStringArray("show_indexed", xVal, 1)
    if (idx.size != x.size) {
        throw OznParseException("show_indexed: array lengths differ (${idx.size} != ${x.size})")
    }
    checkOznWork(x.size.toLong(), cancellation)
    return buildString {
        append('[')
        for (i in x.indices) {
            if (i > 0) append(", ")
            append(idx[i]).append(": ").append(x[i])
        }
        append(']')
    }
}

private fun formatShow2dIndexed(
    rowHdrVal: OznValue,
    colHdrVal: OznValue,
    vsVal: OznValue,
    cancellation: ExecutionControl,
): String {
    val (_, rowLabels) = requireStringArray("show2d_indexed", rowHdrVal, 1)
    val (_, colLabels) = requireStringArray("show2d_indexed", colHdrVal, 1)
    val (vs, cells) = requireStringArray("show2d_indexed", vsVal, 2)
    if (cells.isEmpty()) return "[| |]"
    val rows = vs.axes[0].size
    val cols = vs.axes[1].size
    if ((rowLabels.isNotEmpty() && rowLabels.size != rows) || (colLabels.isNotEmpty() && colLabels.size != cols)) {
        throw OznParseException("show2d_indexed: header length mismatch for ${rows}x$cols grid")
    }
    checkOznWork(cells.size.toLong(), cancellation)
    val rowHdrMax = if (rowLabels.isEmpty()) 0 else rowLabels.maxOf { it.length + 1 }
    val colHdrMax = IntArray(cols) { c ->
        var width = if (colLabels.isEmpty()) 0 else colLabels[c].length
        for (r in 0 until rows) width = maxOf(width, cells[r * cols + c].length)
        width
    }
    return buildString {
        if (colLabels.isEmpty()) {
            append('[')
        } else {
            append("[|").append(if (rowHdrMax == 0) " " else " ".repeat(rowHdrMax + 2))
            for (c in 0 until cols) append(colLabels[c].padStart(colHdrMax[c])).append(": ")
            append("\n ")
        }
        for (r in 0 until rows) {
            append("| ")
            if (rowLabels.isNotEmpty()) append(rowLabels[r].padStart(rowHdrMax - 1)).append(": ")
            for (c in 0 until cols) {
                if (c > 0) append(", ")
                append(cells[r * cols + c].padStart(colHdrMax[c]))
            }
            append("\n ")
        }
        append("|]")
    }
}

private val DZN_RESERVED_KEYWORDS: Set<String> = setOf(
    "ann", "annotation", "any", "array", "bool", "case", "constraint", "default", "diff", "div",
    "else", "elseif", "endif", "enum", "false", "float", "function", "if", "in", "include", "int",
    "intersect", "let", "list", "maximize", "minimize", "mod", "not", "of", "op", "opt", "output",
    "par", "predicate", "record", "satisfy", "set", "solve", "string", "subset", "superset",
    "symdiff", "test", "then", "true", "tuple", "type", "union", "var", "where", "xor",
)

private const val CONTROL_CHAR_LIMIT = 0x20
private const val HEX_RADIX = 16
private const val UNICODE_HEX_DIGITS = 4
