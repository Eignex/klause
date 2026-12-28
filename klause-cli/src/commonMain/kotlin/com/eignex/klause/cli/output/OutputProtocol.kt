package com.eignex.klause.cli.output

import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction

internal enum class Verdict {
    SATISFIABLE,

    // Optimality proven for the last emitted incumbent.
    OPTIMAL,

    // Incumbents found, optimality not proven.
    BEST_FOUND,

    // The objective descends without limit: solutions exist but no optimum.
    UNBOUNDED,

    // Only a complete search that ran to completion may report this.
    UNSATISFIABLE,

    UNKNOWN,
    ;

    // A solution stands beside every verdict but a refutation and an unknown one.
    val hasWitness: Boolean get() = this != UNSATISFIABLE && this != UNKNOWN
}

// An unknown verdict covers causes that call for different responses (a longer budget, a different
// pool, or nothing), so the cause travels alongside it.
internal class VerdictContext(
    val budgetExhausted: Boolean = false,
    val terminationReason: TerminationReason? = null,
    // Absent when preparation ended before strategy selection.
    val completePool: Boolean? = null,
)

internal fun VerdictContext.softVerdictCause(): String = when {
    terminationReason == TerminationReason.Unsupported -> "unsupported feature or operation"
    terminationReason == TerminationReason.RepresentationDeclined -> "required representation declined"
    terminationReason == TerminationReason.Timeout -> "wall timeout"
    terminationReason == TerminationReason.BudgetExhausted -> "fixed work exhausted"
    terminationReason == TerminationReason.Cancelled -> "cancelled"
    terminationReason == TerminationReason.SearchExhausted -> "search exhausted without a global proof"
    terminationReason == TerminationReason.SolutionsRejected -> "the objective rejects every feasible point"
    completePool == false -> "no arm in the pool can prove a verdict"
    budgetExhausted -> "budget exhausted"
    else -> "search stopped without a verdict"
}

// The driver calls begin once, onSolution per solution, onComplete once, and onStatistics last under
// `-s`. Each mode chooses whether to stream solutions or buffer the best one until onComplete.
internal interface OutputProtocol {
    fun begin(optimize: Boolean, maximize: Boolean) {}

    // continuousObjective is the whole value when a continuous column carries cost.
    fun onSolution(rendered: String, objective: Long?, continuousObjective: Double? = null)

    fun onExactSolution(rendered: String, objective: BigFraction)

    fun onComplete(verdict: Verdict)

    fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long)

    fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {}

    // Called before onComplete; only modes that report a stop reason consume it.
    fun onVerdictContext(context: VerdictContext) {}

    // One line per strict global improvement under `-s`, naming the arm. A non-finite continuous value is omitted.
    fun onImprovement(arm: String, objective: Long, continuousObjective: Double? = null, elapsedMs: Long) {
        val continuous = continuousObjective?.takeIf(Double::isFinite)?.let { " continuousObjective=$it" }.orEmpty()
        println("%%%klause-arm: label=$arm objective=$objective$continuous time=$elapsedMs")
    }

    fun onImprovement(arm: String, objective: BigFraction, elapsedMs: Long) {
        println("%%%klause-arm: label=$arm objective=$objective time=$elapsedMs")
    }
}

// Arithmetic-capable modes implement this narrower extension for real, linear, and quadratic results.
internal interface ArithmeticOutput : OutputProtocol {
    fun arithmeticSourceValue(objective: SourceValue): SourceValue? = objective

    fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean

    fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
        rendered?.let { onSolution(it, null) }
    }

    fun onLinearResult(result: LinearOptimizationResult) {}

    fun onLinearSourceResult(result: SourceExecutionResult) {}
}

// Preserves both core and arithmetic delegation when decorating an `OutputProtocol`.
internal open class ForwardingOutput(protected val delegate: OutputProtocol) : ArithmeticOutput {
    override fun begin(optimize: Boolean, maximize: Boolean) = delegate.begin(optimize, maximize)

    override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) =
        delegate.onSolution(rendered, objective, continuousObjective)

    override fun onExactSolution(rendered: String, objective: BigFraction) =
        delegate.onExactSolution(rendered, objective)

    override fun onComplete(verdict: Verdict) = delegate.onComplete(verdict)

    override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) =
        delegate.onStatistics(stats, times, solutions)

    override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) =
        delegate.onAllowanceStatistics(pairs)

    override fun onVerdictContext(context: VerdictContext) = delegate.onVerdictContext(context)

    override fun onImprovement(arm: String, objective: Long, continuousObjective: Double?, elapsedMs: Long) =
        delegate.onImprovement(arm, objective, continuousObjective, elapsedMs)

    override fun onImprovement(arm: String, objective: BigFraction, elapsedMs: Long) =
        delegate.onImprovement(arm, objective, elapsedMs)

    override fun arithmeticSourceValue(objective: SourceValue): SourceValue? =
        if (delegate is ArithmeticOutput) delegate.arithmeticSourceValue(objective) else objective

    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean =
        if (delegate is ArithmeticOutput) {
            delegate.onArithmeticIncumbent(rendered, objective)
        } else {
            delegate.onSolution(rendered, null)
            true
        }

    override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
        val arithmetic = delegate as? ArithmeticOutput
        if (arithmetic != null) {
            arithmetic.onQuadraticResult(rendered, result)
        } else {
            rendered?.let { delegate.onSolution(it, null) }
        }
    }

    override fun onLinearResult(result: LinearOptimizationResult) {
        (delegate as? ArithmeticOutput)?.onLinearResult(result)
    }

    override fun onLinearSourceResult(result: SourceExecutionResult) {
        (delegate as? ArithmeticOutput)?.onLinearSourceResult(result)
    }
}

internal fun OutputProtocol.asArithmetic(): ArithmeticOutput =
    this as? ArithmeticOutput ?: ForwardingOutput(this)
