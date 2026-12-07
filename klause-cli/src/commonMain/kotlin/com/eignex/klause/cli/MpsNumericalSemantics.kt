package com.eignex.klause.cli

import com.eignex.klause.formats.mps.MpsModel
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceSemantics

// The key set of each policy object is the `mps-decimal-semantics-v1` contract: a reader that checks source
// points against it rejects an object with any other key, so the optimality gap is declared on its own line.
internal fun mpsNumericalSemantics(semantics: EffectiveSourceSemantics): String =
    "{\"schema\":\"mps-decimal-semantics-v1\",\"declared\":${mpsPolicy(semantics.declared)}," +
        "\"effective\":${mpsPolicy(semantics.effective)}}"

internal fun mpsOptimalityTolerance(semantics: EffectiveSourceSemantics): String =
    "{\"declared\":${mpsGap(semantics.declared)},\"effective\":${mpsGap(semantics.effective)}}"

// The equilibrated row scale the absolute feasibility tolerance is read on, as its own record beside the fixed
// semantics block: `2^p` times row `r` is the row acceptance measures, and a row absent from `exponents` keeps
// `p = 0`. Null when the tolerance is exact, which reads every row in source units.
internal fun mpsFeasibilityRowScale(model: MpsModel, source: LinearSourceProblem): String? {
    if (source.semantics.effective.feasibilityTolerance?.isExact != false) return null
    val exponents = source.toleranceRowExponents
    val entries = model.constraints.indices.filter { exponents[it] != 0 }
        .joinToString(",") { "${jsonString(model.constraints[it].name)}:${exponents[it]}" }
    return "{\"schema\":\"mps-row-scale-v1\",\"base\":2,\"exponents\":{$entries}}"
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

private fun mpsGap(policy: SourceSemantics): String = policy.optimalityTolerance?.let {
    "{\"absolute\":${rational(it.absolute)},\"relative\":${rational(it.relative)}}"
} ?: "null"

private fun mpsPolicy(policy: SourceSemantics): String {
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
