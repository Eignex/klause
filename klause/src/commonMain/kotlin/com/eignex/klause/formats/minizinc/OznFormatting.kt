package com.eignex.klause.formats.minizinc

import com.eignex.klause.formats.MAX_EXACT_DECIMAL_SCALE
import com.eignex.klause.formats.decimalPower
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
import kotlin.math.abs

// Bounds eager output expansion independently of solver finite-domain storage.
internal const val MAX_OZN_ELEMENTS = 1_000_000

internal fun checkMaterialization(size: Long) {
    if (size > MAX_OZN_ELEMENTS) {
        throw OznParseException(".ozn materialization exceeds $MAX_OZN_ELEMENTS elements")
    }
}

internal fun materializeRange(range: OznValue.RangeV): List<Long> {
    val size = range.size
    checkMaterialization(size.toLong())
    return List(size) { range.lo + it }
}

internal fun formatShowCall(name: String, args: List<OznValue>): String = when (name) {
    "show" -> {
        requireArity(name, args, 1)
        stringifyForShow(args[0])
    }

    "showInt", "show_int" -> {
        requireArity(name, args, 2)
        justifyText(requireInt(name, args[1]).toString(), requireInt(name, args[0]))
    }

    "showFloat", "show_float" -> {
        requireArity(name, args, 3)
        formatFloat(requireInt(name, args[0]), requireInt(name, args[1]), requireFloat(name, args[2]))
    }

    "format" -> formatGeneral(args)

    "format_justify_string" -> formatJustifyString(args)

    "showJSON", "show_json" -> {
        requireArity(name, args, 1)
        stringifyJson(args[0])
    }

    "showDzn", "show_dzn" -> {
        requireArity(name, args, 1)
        stringifyDzn(args[0])
    }

    "show2dDzn" -> {
        requireArity(name, args, 1)
        stringify2dDzn(args[0])
    }

    else -> throw OznParseException("unknown formatting function `$name` in .ozn output")
}

private fun formatGeneral(args: List<OznValue>): String = when (args.size) {
    1 -> stringifyForShow(args[0])

    2 -> justifyText(stringifyForShow(args[1]), requireInt("format", args[0]))

    3 -> {
        val width = requireInt("format", args[0])
        val precision = requireInt("format", args[1])
        when (val value = args[2]) {
            is OznValue.FloatV -> formatFloat(width, precision, value.value)
            is OznValue.IntV -> {
                if (precision < 0L) throw OznParseException("format: negative precision $precision")
                justifyText(value.value.toString(), width)
            }
            else -> formatTruncatedString(width, precision, stringifyForShow(value))
        }
    }

    else -> throw OznParseException("format: expected 1 to 3 arguments, got ${args.size}")
}

private fun formatJustifyString(args: List<OznValue>): String = when (args.size) {
    2 -> justifyText(requireString("format_justify_string", args[1]), requireInt("format_justify_string", args[0]))

    3 -> formatTruncatedString(
        requireInt("format_justify_string", args[0]),
        requireInt("format_justify_string", args[1]),
        requireString("format_justify_string", args[2]),
    )

    else -> throw OznParseException("format_justify_string: expected 2 or 3 arguments, got ${args.size}")
}

private fun requireString(name: String, value: OznValue): String =
    (value as? OznValue.StringV)?.value ?: throw OznParseException("$name: expected string, got $value")

private fun formatTruncatedString(width: Long, precision: Long, text: String): String {
    if (precision < 0L) throw OznParseException("format: negative precision $precision")
    val limit = minOf(precision, text.length.toLong()).toInt()
    return justifyText(text.substring(0, limit), width)
}

private fun requireArity(name: String, args: List<OznValue>, expected: Int) {
    if (args.size != expected) {
        throw OznParseException("$name: expected $expected argument(s), got ${args.size}")
    }
}

private fun requireInt(name: String, value: OznValue): Long =
    (value as? OznValue.IntV)?.value ?: throw OznParseException("$name: expected integer, got $value")

private fun requireFloat(name: String, value: OznValue): Double = when (value) {
    is OznValue.FloatV -> value.value
    is OznValue.IntV -> value.value.toDouble()
    else -> throw OznParseException("$name: expected float, got $value")
}

private fun justifyText(text: String, width: Long): String {
    if (width == Long.MIN_VALUE) {
        throw OznParseException(".ozn formatting width exceeds supported size")
    }
    val target = abs(width)
    checkMaterialization(target)
    val pad = target.toInt() - text.length
    if (pad <= 0) return text
    val spaces = " ".repeat(pad)
    return if (width >= 0L) spaces + text else text + spaces
}

private fun formatFloat(width: Long, precision: Long, value: Double): String {
    if (precision < 0L) throw OznParseException("show_float: negative precision $precision")
    if (precision > MAX_EXACT_DECIMAL_SCALE.toLong()) {
        throw OznParseException("show_float: precision $precision exceeds supported limit")
    }
    val body = when {
        value.isNaN() -> "nan"
        value == Double.POSITIVE_INFINITY -> "inf"
        value == Double.NEGATIVE_INFINITY -> "-inf"
        else -> formatFiniteFloat(value, precision.toInt())
    }
    return justifyText(body, width)
}

private fun formatFiniteFloat(value: Double, precision: Int): String {
    val negative = value < 0.0 || (value == 0.0 && value.toRawBits() < 0L)
    val fraction = requireNotNull(BigFraction.ofDouble(abs(value)))
    val scaledNum = fraction.num * decimalPower(precision)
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

// Render a value as it appears inside `show()` — MZN's textual form.
internal fun stringifyForShow(v: OznValue): String = when (v) {
    is OznValue.IntV -> v.value.toString()

    is OznValue.FloatV -> stringifyFloatForShow(v.value)

    is OznValue.BoolV -> v.value.toString()

    is OznValue.StringV -> v.value

    is OznValue.RangeV -> "${v.lo}..${v.hi}"

    is OznValue.SetV -> v.values.joinToString(", ", "{", "}")

    is OznValue.ArrayV -> if (v.axes.size == 2) {
        stringify2d(v)
    } else {
        v.elements.joinToString(", ", "[", "]") { stringifyForShow(it) }
    }
}

private fun stringifyFloatForShow(value: Double): String {
    if (value >= Long.MIN_VALUE.toDouble() && value < TWO_POW_63 && value == value.toLong().toDouble()) {
        return "${value.toLong()}.0"
    }
    return value.toString()
}

private const val TWO_POW_63: Double = 9223372036854775808.0

internal fun stringify2d(v: OznValue): String {
    val a = (v as? OznValue.ArrayV)?.takeIf { it.axes.size == 2 }
        ?: throw OznParseException("show2d: expected 2D array, got $v")
    return render2dGrid(a, ::stringifyForShow)
}

internal fun stringify3d(v: OznValue): String {
    val a = (v as? OznValue.ArrayV)?.takeIf { it.axes.size == 3 }
        ?: throw OznParseException("show3d: expected 3D array, got $v")
    return a.elements.joinToString(", ", "[", "]") { stringifyForShow(it) }
}

// Render a value in top-level `output [...]` context.
internal fun stringifyForOutput(v: OznValue): String = when (v) {
    is OznValue.StringV -> v.value
    is OznValue.ArrayV -> if (v.axes.size == 1) {
        v.elements.joinToString("") { stringifyForOutput(it) }
    } else {
        stringifyForShow(v)
    }
    else -> stringifyForShow(v)
}

private fun stringifyJson(v: OznValue): String = when (v) {
    is OznValue.IntV -> v.value.toString()

    is OznValue.BoolV -> v.value.toString()

    is OznValue.FloatV -> {
        if (!v.value.isFinite()) throw OznParseException("showJSON: non-finite float ${v.value}")
        stringifyFloatForShow(v.value)
    }

    is OznValue.StringV -> quoteJsonString(v.value)

    is OznValue.RangeV -> when {
        v.lo > v.hi -> "{\"set\": []}"
        v.lo == v.hi -> "{\"set\": [${v.lo}]}"
        else -> "{\"set\": [[${v.lo}, ${v.hi}]]}"
    }

    is OznValue.SetV -> stringifyJsonSet(v.values)

    is OznValue.ArrayV -> {
        checkJsonArraySize(v.axes)
        stringifyJsonArray(v.elements, v.axes, 0, 0)
    }
}

private fun stringifyJsonSet(raw: LongArray): String {
    if (raw.isEmpty()) return "{\"set\": []}"
    val sorted = raw.distinct().sorted()
    val sb = StringBuilder("{\"set\": [")
    var idx = 0
    var first = true
    while (idx < sorted.size) {
        val start = sorted[idx]
        var end = start
        while (idx + 1 < sorted.size && sorted[idx + 1] == end + 1L) {
            idx++
            end = sorted[idx]
        }
        if (!first) sb.append(", ")
        first = false
        if (start == end) sb.append(start) else sb.append('[').append(start).append(", ").append(end).append(']')
        idx++
    }
    sb.append("]}")
    return sb.toString()
}

private fun checkJsonArraySize(axes: List<OznValue.RangeV>) {
    var nodes = 1L
    for (axis in axes) {
        val size = axis.size.toLong()
        if (size == 0L) return
        nodes = mulExact(nodes, size)
        checkMaterialization(nodes)
    }
}

private fun stringifyJsonArray(
    elements: List<OznValue>,
    axes: List<OznValue.RangeV>,
    dim: Int,
    offset: Int,
): String {
    val count = axes[dim].size
    checkMaterialization(count.toLong())
    if (dim == axes.lastIndex) {
        return (0 until count).joinToString(", ", "[", "]") { i -> stringifyJson(elements[offset + i]) }
    }
    var stride = 1L
    for (d in dim + 1 until axes.size) {
        stride *= axes[d].size.toLong()
    }
    val sb = StringBuilder("[")
    for (i in 0 until count) {
        if (i > 0) sb.append(", ")
        sb.append(stringifyJsonArray(elements, axes, dim + 1, offset + (i * stride).toInt()))
    }
    sb.append(']')
    return sb.toString()
}

private fun quoteJsonString(text: String): String = buildString(text.length + 2) {
    append('"')
    for (ch in text) {
        when (ch) {
            '"' -> append("\\\"")
            '\\' -> append("\\\\")
            '\b' -> append("\\b")
            '\u000C' -> append("\\f")
            '\n' -> append("\\n")
            '\r' -> append("\\r")
            '\t' -> append("\\t")
            else -> if (ch.code < CONTROL_CHAR_LIMIT) {
                append("\\u")
                append(ch.code.toString(HEX_RADIX).padStart(UNICODE_HEX_DIGITS, '0'))
            } else {
                append(ch)
            }
        }
    }
    append('"')
}

private fun stringifyDzn(v: OznValue): String = when (v) {
    is OznValue.StringV -> quoteDznString(v.value)

    is OznValue.ArrayV -> {
        val oneBased1d = v.axes.size == 1 && v.elements.isNotEmpty() &&
            v.axes[0].lo == 1L && v.axes[0].hi == v.elements.size.toLong()
        if (oneBased1d) {
            v.elements.joinToString(", ", "[", "]") { stringifyDzn(it) }
        } else {
            val axisText = v.axes.joinToString(", ") { "${it.lo}..${it.hi}" }
            val body = v.elements.joinToString(", ", "[", "]") { stringifyDzn(it) }
            "array${v.axes.size}d($axisText, $body)"
        }
    }

    else -> stringifyForShow(v)
}

private fun stringify2dDzn(v: OznValue): String {
    val a = (v as? OznValue.ArrayV)?.takeIf { it.axes.size == 2 }
        ?: throw OznParseException("show2dDzn: expected 2D array, got $v")
    val oneBased = a.axes[0].lo == 1L && a.axes[1].lo == 1L
    return if (oneBased) render2dGrid(a, ::stringifyDzn) else stringifyDzn(a)
}

private fun render2dGrid(a: OznValue.ArrayV, renderElem: (OznValue) -> String): String {
    val rows = a.axes[0].size
    val cols = a.axes[1].size
    checkMaterialization(rows.toLong())
    val sb = StringBuilder("[|")
    for (i in 0 until rows) {
        for (j in 0 until cols) {
            sb.append(renderElem(a.elements[i * cols + j]))
            if (j < cols - 1) sb.append(", ")
        }
        sb.append("|")
    }
    sb.append("]")
    return sb.toString()
}

private fun quoteDznString(text: String): String = buildString(text.length + 2) {
    append('"')
    for (ch in text) {
        when (ch) {
            '"' -> append("\\\"")
            '\\' -> append("\\\\")
            '\n' -> append("\\n")
            '\r' -> append("\\r")
            '\t' -> append("\\t")
            else -> append(ch)
        }
    }
    append('"')
}

private const val CONTROL_CHAR_LIMIT = 0x20
private const val HEX_RADIX = 16
private const val UNICODE_HEX_DIGITS = 4
