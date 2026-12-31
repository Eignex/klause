package com.eignex.klause.cli

// The ten header rows of an NL source, each with its line end. A row left out states a text source of a linear
// model without discrete variables, nonzeros or common expressions.
//
// `dimensions` counts variables, constraints, objectives, ranges, equations and, when present, logical
// constraints. `nonlinear` counts nonlinear constraints and objectives, then any complementarity conditions, and
// `nonlinearVariables` counts the variables nonlinear in constraints, in objectives and in both. `nonzeros`
// counts Jacobian and gradient entries. `arithmetic` is the byte order of a binary `encoding`, 1 for little endian.
internal fun nlHeaderRows(
    dimensions: String,
    nonlinear: String = "0 0",
    nonlinearVariables: String = "0 0 0",
    discrete: String = "0 0 0 0 0",
    nonzeros: String = "0 0",
    commonExpressions: String = "0 0 0 0 0",
    encoding: Char = 'g',
    arithmetic: Int = 0,
): String = """
    ${encoding}3 1 1 0
     $dimensions
     $nonlinear
     0 0
     $nonlinearVariables
     0 0 $arithmetic 1
     $discrete
     $nonzeros
     0 0
     $commonExpressions
""".trimIndent() + "\n"

// Spaces in [expression] separate its lines.
internal fun solveSingleNlRow(
    expression: String,
    row: String,
    bound: String,
    exact: Boolean = true,
    nodeLimit: Int = 100,
    logical: String? = null,
    nativeWorkLimit: Int? = 100000,
): String {
    val lines = expression.replace(' ', '\n')
    val body = if (logical == null) lines else "$lines\nL0\n$logical"
    val mode = if (exact) listOf("--exact") else buildList {
        addAll(listOf("--param", "node-limit=$nodeLimit"))
        if (nativeWorkLimit != null) addAll(listOf("--param", "nra-work-limit=$nativeWorkLimit"))
    }
    return solveSource(
        ".nl",
        nlHeaderRows(
            "1 1 0 0 1 ${if (logical == null) 0 else 1}", nonlinear = "1 0", nonlinearVariables = "1 0 0",
        ) + listOf("C0", body, "r", row, "b", bound, "").joinToString("\n"),
        *mode.toTypedArray(), "-p", "1", "-e", "cp",
    )
}

internal fun optimizeUnary(
    opcode: Int,
    bounds: String,
    exact: Boolean = true,
    argument: String = "v0",
    minimize: Boolean = false,
    logical: String? = null,
    options: List<String> = emptyList(),
    gradientCoefficient: String? = null,
): String {
    val variables = bounds.lineSequence().count()
    val objective = if (logical == null) argument else "$argument\nL0\n$logical"
    val gradient = gradientCoefficient?.let { "\nG0 1\n0 $it" }.orEmpty()
    val mode = if (exact) arrayOf("--exact") else arrayOf(
        "--param", "node-limit=100", "--param", "nra-work-limit=100000",
    )
    return solveSource(
        ".nl",
        nlHeaderRows(
            "$variables 0 1 0 0 ${if (logical == null) 0 else 1}", nonlinear = "0 1",
            nonlinearVariables = "0 $variables 0", nonzeros = "0 ${if (gradientCoefficient == null) 0 else 1}",
        ) + listOf("O0 ${if (minimize) 0 else 1}", "o$opcode", objective, "b\n$bounds$gradient").joinToString("\n"),
        *mode, *options.toTypedArray(), "-p", "1", "-e", "cp",
    )
}
