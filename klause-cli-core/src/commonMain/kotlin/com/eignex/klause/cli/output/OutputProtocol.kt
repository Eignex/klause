package com.eignex.klause.cli.output

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
enum class Verdict {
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

    val label: String = name.lowercase().replace('_', '-')

    // A solution stands beside every verdict but a refutation and an unknown one.
    val hasWitness: Boolean get() = this != UNSATISFIABLE && this != UNKNOWN
}

// An unknown verdict covers causes that call for different responses (a longer budget, a different
// pool, or nothing), so the cause travels alongside it.
@InternalKlauseApi
class VerdictContext(
    val budgetExhausted: Boolean = false,
    val terminationReason: TerminationReason? = null,
    // Absent when preparation ended before strategy selection.
    val completePool: Boolean? = null,
)

@InternalKlauseApi
fun VerdictContext.softVerdictCause(): String = when {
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
@InternalKlauseApi
interface OutputProtocol {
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

    fun arithmeticSourceValue(objective: SourceValue): SourceValue? = objective

    fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
        onSolution(rendered, null)
        return true
    }

    fun onQuadraticResult(result: QuadraticOptimizationResult) {}

    // The bound that the objective approaches and no point attains.
    fun onUnattainedLimit(bound: SourceBound) {}

    fun onLinearSourceResult(result: SourceExecutionResult) {}
}
