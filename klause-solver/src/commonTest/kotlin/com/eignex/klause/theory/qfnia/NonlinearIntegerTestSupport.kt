package com.eignex.klause.theory.qfnia

import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.defaultIrSemantics

internal fun integerProblem(text: String): NonlinearIntegerProblem =
    SmtLibPolynomial.parse(text).integerSource(defaultIrSemantics)
