package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.ExecutionControl

internal object SmtLibPolynomial {
    fun parse(text: String, cancellation: ExecutionControl = ExecutionControl.Never): SmtLibPolynomialProblem {
        val commands = SExprReader(text).readAll().map(::scalarCommand)
        val declared = commands.filterIsInstance<SmtScalarCommand.Declaration>().map { polynomialSymbol(it.spelling) }
        return captureSmtFormula(commands, cancellation, smtLibSemantics.resolve(), declared.toSet())
    }
}
