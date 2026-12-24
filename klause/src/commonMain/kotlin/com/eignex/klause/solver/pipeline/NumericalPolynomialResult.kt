package com.eignex.klause.solver.pipeline

internal sealed interface NumericalPolynomialResult {
    data object Unsupported : NumericalPolynomialResult
    class Satisfaction(val execution: PolynomialTheoryExecution) : NumericalPolynomialResult
    class Optimization(val execution: OpenTheoryExecution.Optimize) : NumericalPolynomialResult
}
