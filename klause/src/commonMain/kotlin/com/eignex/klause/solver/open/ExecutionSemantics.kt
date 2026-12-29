package com.eignex.klause.solver.open

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.requireMatchingSemantics
import com.eignex.klause.result.withSourceSemantics as withFiniteSourceSemantics

internal fun OpenTheoryExecution.withSourceSemantics(semantics: EffectiveSourceSemantics?): OpenTheoryExecution {
    if (semantics == null) return this
    requireMatchingSemantics("execution", this.semantics, semantics)
    return when (this) {
        is OpenTheoryExecution.Satisfy -> {
            val qualified = result.withSourceSemantics(semantics)
            if (qualified === result) this else copy(result = qualified)
        }
        is OpenTheoryExecution.Optimize -> {
            requireMatchingSemantics("execution", acceptedIncumbent?.sample?.semantics, semantics)
            val qualified = result.withSourceSemantics(semantics)
            if (this.semantics === semantics && qualified === result) this else {
                OpenTheoryExecution.Optimize(qualified, evidence, semantics)
            }
        }
    }
}

internal fun OpenTheoryOptimum.withSourceSemantics(semantics: EffectiveSourceSemantics): OpenTheoryOptimum {
    requireMatchingSemantics("execution", this.semantics, semantics)
    requireMatchingSemantics("execution", linearResult?.semantics, semantics)
    if (this.semantics === semantics) return this
    return when (this) {
        is OpenTheoryOptimum.Optimal -> copy(semantics = semantics)
        is OpenTheoryOptimum.ExactOptimal -> copy(semantics = semantics)
        is OpenTheoryOptimum.Infeasible -> copy(semantics = semantics)
        is OpenTheoryOptimum.Unbounded -> copy(semantics = semantics)
        is OpenTheoryOptimum.Bounded -> copy(semantics = semantics)
    }
}

internal fun QuadraticOptimizationExecution.withSourceSemantics(
    semantics: EffectiveSourceSemantics?,
): QuadraticOptimizationExecution {
    if (semantics == null) return this
    requireMatchingSemantics("execution", this.semantics, semantics)
    requireMatchingSemantics("execution", acceptedIncumbent?.incumbent?.sample?.semantics, semantics)
    if (this.semantics === semantics) return this
    return copy(semantics = semantics).also { it.retainPublication(acceptedIncumbent) }
}

internal fun PolynomialTheoryExecution.withSourceSemantics(
    semantics: EffectiveSourceSemantics?,
): PolynomialTheoryExecution = if (semantics == null) this else copy(result = result.withSourceSemantics(semantics))

internal fun PolynomialOptimizationExecution.withSourceSemantics(
    semantics: EffectiveSourceSemantics?,
): PolynomialOptimizationExecution =
    if (semantics == null) this else copy(result = result.withFiniteSourceSemantics(semantics))

internal fun TranscendentalTheoryExecution.withSourceSemantics(
    semantics: EffectiveSourceSemantics,
): TranscendentalTheoryExecution = copy(result = result.withSourceSemantics(semantics))
