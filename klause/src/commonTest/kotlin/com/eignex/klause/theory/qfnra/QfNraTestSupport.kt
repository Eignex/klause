package com.eignex.klause.theory.qfnra

import com.eignex.klause.formats.smtlib.SmtLibPolynomialProblem

// Solves the parsed formula over all of its declared Booleans and reals.
internal fun SmtLibPolynomialProblem.solve(
    params: QfNraParams = QfNraParams(),
    condition: PolynomialCondition = PolynomialCondition(),
): QfNraResult = solveQfNra(formula, boolCount, realCount, params, condition)
