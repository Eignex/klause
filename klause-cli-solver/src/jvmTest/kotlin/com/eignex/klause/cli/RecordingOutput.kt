package com.eignex.klause.cli

import com.eignex.klause.cli.driver.SolverOutputProtocol
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertIs

open class NoopOutputProtocol : SolverOutputProtocol {
    override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) = Unit
    override fun onExactSolution(rendered: String, objective: BigFraction) = Unit
    override fun onComplete(verdict: Verdict) = Unit
    override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) = Unit
    override fun onImprovement(arm: String, objective: Long, continuousObjective: Double?, elapsedMs: Long) = Unit
    override fun onImprovement(arm: String, objective: BigFraction, elapsedMs: Long) = Unit
}

// Accepts every arithmetic incumbent and keeps it with the terminal callbacks, which `delegate` does not receive.
// Every other callback still reaches `delegate`.
open class RecordingOutput(delegate: OutputProtocol = NoopOutputProtocol()) :
    OutputProtocol by delegate, SolverOutputProtocol {
    override fun unwrap(): OutputProtocol = this
    val incumbents = mutableListOf<Pair<String, SourceValue>>()
    var sourceResult: SourceExecutionResult? = null
        private set
    var verdictContext: VerdictContext? = null
        private set
    var verdict: Verdict? = null
        private set

    val rationalIncumbents: List<Pair<String, BigFraction>>
        get() = incumbents.map { (rendered, objective) -> rendered to assertIs<SourceValue.Rational>(objective).value }

    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean =
        incumbents.add(rendered to objective)

    override fun onLinearSourceResult(result: SourceExecutionResult) {
        sourceResult = result
    }

    override fun onVerdictContext(context: VerdictContext) {
        verdictContext = context
    }

    override fun onComplete(verdict: Verdict) {
        this.verdict = verdict
    }
}
