package com.eignex.klause.formats.nl

internal class NlHeader(
    val variables: Int,
    val rows: Int,
    val objectives: Int,
    val binary: Int,
    val general: Int,
    val jacobianEntries: Long,
    val gradientEntries: Long,
) {
    val continuous: Int get() = variables - binary - general
}

internal fun NlLines.readAffineHeader(): NlHeader {
    val first = read("NL encoding")
    if (first.tag == 'b') first.error("binary NL input is unsupported")
    if (first.tag != 'g') first.error("expected an ASCII NL header")
    val options = first.fields.first().substring(1).toIntOrNull()
    if (options == null || options < 0 || first.fields.size - 1 < options) first.error("invalid NL option count")

    val dimensions = read("model dimensions")
    val variables = dimensions.count(0)
    val rows = dimensions.count(1)
    val objectives = dimensions.count(2)
    if (objectives > 1) dimensions.error("multiple NL objectives are unsupported")
    if (dimensions.fields.size > 5 && dimensions.count(5) != 0) dimensions.error("logical NL constraints are unsupported")

    val nonlinear = read("nonlinear dimensions")
    if (nonlinear.count(0) != 0 || nonlinear.count(1) != 0) nonlinear.error("nonlinear NL expressions are unsupported")
    if (nonlinear.fields.drop(2).any { it.toIntOrNull() != 0 }) nonlinear.error("NL complementarity is unsupported")
    read("network constraint counts").requireZero("NL network constraints")
    read("nonlinear variable counts").requireZero("nonlinear NL variables")
    val library = read("function counts and arithmetic flags")
    if (library.count(0) != 0) library.error("NL network variables are unsupported")
    if (library.count(1) != 0) library.error("imported NL functions are unsupported")

    val discrete = read("discrete variable counts")
    val binary = discrete.count(0)
    val general = discrete.count(1)
    if (binary > variables || general > variables - binary) discrete.error("invalid discrete column counts")
    if (discrete.fields.drop(2).any { it.toIntOrNull() != 0 }) discrete.error("nonlinear NL integers are unsupported")

    val nonzeros = read("Jacobian and gradient counts")
    val jacobian = nonzeros.longCount(0)
    val gradient = nonzeros.longCount(1)
    val names = read("maximum label lengths")
    names.count(0)
    names.count(1)
    read("common expression counts").requireZero("NL common expressions")
    return NlHeader(variables, rows, objectives, binary, general, jacobian, gradient)
}

private fun NlLine.requireZero(role: String) {
    if (fields.any { it.toIntOrNull() != 0 }) error("$role are unsupported")
}
