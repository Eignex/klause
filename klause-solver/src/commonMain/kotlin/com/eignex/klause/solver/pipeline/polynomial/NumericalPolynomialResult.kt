package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.theory.PolynomialTheoryExecution

internal sealed interface NumericalPolynomialResult {
    data object Unsupported : NumericalPolynomialResult
    class Satisfaction(val execution: PolynomialTheoryExecution) : NumericalPolynomialResult
    class Optimization(val execution: OpenTheoryExecution.Optimize) : NumericalPolynomialResult
}
