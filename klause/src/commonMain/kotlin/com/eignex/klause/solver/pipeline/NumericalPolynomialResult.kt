package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryExecution

internal sealed interface NumericalPolynomialResult {
    data object Unsupported : NumericalPolynomialResult
    class Satisfaction(val execution: PolynomialTheoryExecution) : NumericalPolynomialResult
    class Optimization(val execution: OpenTheoryExecution.Optimize) : NumericalPolynomialResult
}
