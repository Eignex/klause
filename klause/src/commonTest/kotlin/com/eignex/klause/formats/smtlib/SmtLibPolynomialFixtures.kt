package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.ExecutionControl

internal object SmtLibPolynomial {
    fun parse(text: String, cancellation: ExecutionControl = ExecutionControl.Never): SmtLibPolynomialProblem {
        val commands = SExprReader(text).readAll().map(::scalarCommand)
        val declared = commands.filterIsInstance<SmtScalarCommand.Declaration>().map { polynomialSymbol(it.spelling) }
        return captureSmtFormula(commands, cancellation, smtLibSemantics.resolve(), declared.toSet())
    }
}

// Declares the space separated names, each kind in its own numbering, and asserts every formula in turn.
internal fun polynomialSource(
    vararg assertions: String,
    reals: String = "",
    bools: String = "",
): SmtLibPolynomialProblem {
    fun declare(names: String, sort: String) =
        names.split(' ').filter { it.isNotEmpty() }.map { "(declare-const $it $sort)" }
    val commands = declare(reals, "Real") + declare(bools, "Bool") + assertions.map { "(assert $it)" }
    return SmtLibPolynomial.parse(commands.joinToString("\n"))
}
