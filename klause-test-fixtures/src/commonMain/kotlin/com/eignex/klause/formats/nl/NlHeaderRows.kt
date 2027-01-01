package com.eignex.klause.formats.nl

import com.eignex.klause.InternalKlauseApi

// The ten header rows of an NL source, each with its line end. A row left out states a text source of a linear model
// without discrete variables, nonzeros or common expressions.
//
// `dimensions` counts variables, constraints, objectives, ranges, equations and, when present, logical constraints.
// `nonlinear` counts nonlinear constraints and objectives, then any complementarity conditions, and
// `nonlinearVariables` counts the variables nonlinear in constraints, in objectives and in both. `nonzeros` counts
// Jacobian and gradient entries. `arithmetic` is the byte order of a binary `encoding`, 1 for little endian.
@InternalKlauseApi
fun nlHeaderRows(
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

// Spaces in [body] separate its lines.
@InternalKlauseApi
fun singleRowModel(body: String, row: String, bound: String): String =
    nlHeaderRows("1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0") +
        listOf("C0", body.replace(' ', '\n'), "r", row, "b", bound).joinToString("\n")
