package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.result.QuadraticOptimizationResult

internal fun SourceWitnessPublication.callbacks(original: SourceExecutionCallbacks): SourceExecutionCallbacks {
    val finite = FiniteSolveCallbacks(
        { sample -> if (accept(sample)) original.finite.onSample(sample) },
        { improvement -> if (accept(improvement.sample)) original.finite.onImprovement(improvement) },
    )
    val linear: (SourceIncumbentPublication) -> Unit = { publication ->
        if (accept(publication.sample)) original.onLinearIncumbent?.invoke(publication)
    }
    val quadratic: (QuadraticIncumbentPublication) -> Unit = { publication ->
        if (accept(publication.incumbent.sample)) original.onQuadraticIncumbent?.invoke(publication)
    }
    return original.onLinearSourceIncumbent?.let {
        SourceExecutionCallbacks(it, finite, linear, quadratic)
    } ?: SourceExecutionCallbacks(finite, linear, quadratic)
}

internal fun SourceWitnessPublication.qualify(result: SourceExecutionResult): SourceExecutionResult {
    fun check(verdict: OpenTheoryResult) {
        if (verdict is OpenTheoryResult.Sat) accept(verdict.assignment)
    }
    when (result) {
        is SourceExecutionResult.Linear -> when (val execution = result.result) {
            is OpenTheoryExecution.Satisfy -> check(execution.result)
            is OpenTheoryExecution.Optimize -> {
                execution.acceptedIncumbent?.sample?.let(::accept)
                when (val optimum = execution.result) {
                    is OpenTheoryOptimum.Optimal -> accept(optimum.assignment)
                    is OpenTheoryOptimum.ExactOptimal -> accept(optimum.assignment)
                    is OpenTheoryOptimum.Unbounded -> accept(optimum.witness)
                    is OpenTheoryOptimum.Bounded -> optimum.incumbent?.let(::accept)
                    is OpenTheoryOptimum.Infeasible -> Unit
                }
            }
        }
        is SourceExecutionResult.Polynomial -> check(result.result.result)
        is SourceExecutionResult.Transcendental -> check(result.result.result)
        is SourceExecutionResult.Quadratic -> {
            result.result.acceptedIncumbent?.incumbent?.sample?.let(::accept)
            (result.result.result as? QuadraticOptimizationResult.WithIncumbent)?.incumbent?.sample?.let(::accept)
        }
        is SourceExecutionResult.TranscendentalOptimization, is SourceExecutionResult.Finite,
        is SourceExecutionResult.Declined,
        is SourceExecutionResult.Prepared, is SourceExecutionResult.Refuted -> Unit
    }
    return if (failed) withhold(result).also {
        it.preparationStats = result.preparationStats
    } else result
}

private fun SourceWitnessPublication.withhold(result: SourceExecutionResult): SourceExecutionResult {
    fun unknown(verdict: OpenTheoryResult) = OpenTheoryResult.Unknown(reason, verdict.stats, verdict.semantics)
    return when (result) {
        is SourceExecutionResult.Linear -> SourceExecutionResult.Linear(result.invocation,
            when (val execution = result.result) {
                is OpenTheoryExecution.Satisfy -> OpenTheoryExecution.Satisfy(unknown(execution.result))
                is OpenTheoryExecution.Optimize -> OpenTheoryExecution.Optimize(OpenTheoryOptimum.Bounded(
                    null, null, reason, execution.result.stats, semantics = execution.semantics,
                ))
            })
        is SourceExecutionResult.Polynomial -> SourceExecutionResult.Polynomial(result.invocation,
            result.result.copy(result = unknown(result.result.result)))
        is SourceExecutionResult.Transcendental -> SourceExecutionResult.Transcendental(result.invocation,
            result.result.copy(result = unknown(result.result.result)))
        is SourceExecutionResult.Quadratic -> SourceExecutionResult.Quadratic(result.invocation,
            result.result.copy(result = QuadraticOptimizationResult.Unknown(null, reason,
                result.result.result.sense, result.result.result.stats)))
        else -> SourceExecutionResult.Declined(result.invocation, reason)
    }
}
