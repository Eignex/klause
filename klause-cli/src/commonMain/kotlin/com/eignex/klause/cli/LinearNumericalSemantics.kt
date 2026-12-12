package com.eignex.klause.cli

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics

// Existing source checkers require these policy keys. The optimality gap has its own record.
internal fun linearNumericalSemantics(semantics: EffectiveSourceSemantics): String =
    "{\"schema\":\"${semantics.effective.format.name.lowercase()}-decimal-semantics-v1\"," +
        "\"declared\":${linearPolicy(semantics.declared)}," +
        "\"effective\":${linearPolicy(semantics.effective)}}"

internal fun linearOptimalityTolerance(semantics: EffectiveSourceSemantics): String =
    "{\"declared\":${linearGap(semantics.declared)},\"effective\":${linearGap(semantics.effective)}}"

// The equilibrated scale of the rows a witness needs it for, as its own record beside the fixed semantics block:
// `2^p` times row `r` is the row acceptance measures, and a row absent from `exponents` keeps `p = 0`, the absolute
// tolerance as written. [exponents] maps source row indexes, in row order, into [rowNames].
internal fun linearFeasibilityRowScale(format: SourceFormat, rowNames: List<String>, exponents: Map<Int, Int>): String {
    val entries = exponents.entries.filter { it.value != 0 }
        .joinToString(",") { (index, exponent) ->
            val key = if (format == SourceFormat.LP) index.toString() else rowNames[index]
            "${jsonString(key)}:$exponent"
        }
    return "{\"schema\":\"${format.name.lowercase()}-row-scale-v1\",\"base\":2,\"exponents\":{$entries}}"
}

private fun jsonString(value: String): String = buildString {
    append('"')
    for (character in value) {
        when {
            character == '"' || character == '\\' -> append('\\').append(character)
            character < ' ' -> append("\\u").append(character.code.toString(16).padStart(4, '0'))
            else -> append(character)
        }
    }
    append('"')
}

private fun rational(value: SemanticRational?): String = value?.let {
    "\"${it.numerator}/${it.denominator}\""
} ?: "null"

private fun linearGap(policy: SourceSemantics): String = policy.optimalityTolerance?.let {
    "{\"absolute\":${rational(it.absolute)},\"relative\":${rational(it.relative)}}"
} ?: "null"

private fun linearPolicy(policy: SourceSemantics): String {
    val tolerance = checkNotNull(policy.feasibilityTolerance)
    val integers = checkNotNull(policy.undeclaredIntegers)
    val reals = checkNotNull(policy.undeclaredReals)
    fun integer(value: Long?): String = value?.let { "\"$it\"" } ?: "null"
    return "{\"numericAuthority\":\"${policy.numericAuthority}\"," +
        "\"feasibilityTolerance\":{\"absolute\":${rational(tolerance.absolute)}," +
        "\"relative\":${rational(tolerance.relative)}}," +
        "\"undeclaredIntegers\":{\"lower\":${integer(integers.lower)},\"upper\":${integer(integers.upper)}}," +
        "\"undeclaredReals\":{\"lower\":${rational(reals.lower)},\"upper\":${rational(reals.upper)}}," +
        "\"integrality\":\"exact\",\"objective\":\"exact\"}"
}
