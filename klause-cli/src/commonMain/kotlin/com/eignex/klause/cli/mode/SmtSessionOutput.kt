package com.eignex.klause.cli.mode

import com.eignex.klause.cli.output.ArithmeticOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.output.softVerdictCause
import com.eignex.klause.cli.stats.caStatPairs
import com.eignex.klause.cli.stats.lpStatPairs
import com.eignex.klause.cli.stats.lsStatPairs
import com.eignex.klause.cli.stats.openTheoryStatPairs
import com.eignex.klause.cli.stats.portfolioStatPairs
import com.eignex.klause.cli.stats.presolveStatPairs
import com.eignex.klause.cli.stats.searchStatPairs
import com.eignex.klause.formats.smtlib.SmtSessionModel
import com.eignex.klause.formats.smtlib.SmtSessionResult
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.result.LinearOptimizationResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.util.numbers.BigFraction

internal class SmtSessionOutput(
    private val interpretation: () -> SmtSessionModel?,
    private val comment: (String) -> Unit,
    private val objective: () -> BigFraction?,
    private val emitStatistics: Boolean = true,
) : ArithmeticOutput {
    private var witnessed = false
    private var status = "unknown"
    private var reason: String? = null
    private var optimize = false
    private var maximize = false
    private var unbounded = false
    private val optimization = SmtOptimizationOutput(comment)
    private val statistics = ArrayList<Pair<String, String>>()

    override fun begin(optimize: Boolean, maximize: Boolean) {
        this.optimize = optimize
        this.maximize = maximize
    }
    override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
        witnessed = true
        this.objective()?.let { comment("objective=$it") } ?: run {
            if (continuousObjective != null) comment("objective=$continuousObjective")
            else if (objective != null) comment("objective=$objective")
        }
    }
    override fun onExactSolution(rendered: String, objective: BigFraction) {
        witnessed = true
        comment("objective=${this.objective() ?: objective}")
    }
    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
        witnessed = true
        if (optimize) comment("objective=${smtObjective(objective)}")
        return true
    }
    override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
        if (rendered != null) witnessed = true
        optimization.quadratic(result, witnessed = rendered != null)
    }
    override fun onLinearResult(result: LinearOptimizationResult) = optimization.linear(result)
    override fun onVerdictContext(context: VerdictContext) {
        reason = context.softVerdictCause()
    }
    override fun onComplete(verdict: Verdict) {
        status = smtStatus(verdict)
        unbounded = optimize && verdict == Verdict.UNBOUNDED
        if (optimize) comment(optimization.completion(verdict))
        if (status == "unknown") reason?.let(comment)
    }
    override fun onStatistics(stats: SolveStats, solveTimeMs: Long, solutions: Long) {
        val pairs = listOf("solveTime" to "${solveTimeMs / 1000.0}", "solutions" to "$solutions") +
            presolveStatPairs(stats) + searchStatPairs(stats) + caStatPairs(stats) +
            openTheoryStatPairs(stats, solveTimeMs) + lpStatPairs(stats) + lsStatPairs(stats, solveTimeMs) +
            portfolioStatPairs(stats)
        onAllowanceStatistics(pairs)
    }
    override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {
        statistics += pairs
        if (emitStatistics) pairs.forEach { (key, value) -> comment("$key=$value") }
    }
    override fun onImprovement(arm: String, objective: Long, continuousObjective: Double?, elapsedMs: Long) {
        if (emitStatistics) comment("arm=$arm objective=${continuousObjective ?: objective} time=$elapsedMs")
    }
    override fun onImprovement(arm: String, objective: BigFraction, elapsedMs: Long) {
        if (emitStatistics) comment("arm=$arm objective=$objective time=$elapsedMs")
    }
    fun result(): SmtSessionResult = SmtSessionResult(
        status = status,
        model = interpretation().takeIf { witnessed && status != "unsat" },
        reasonUnknown = reason?.takeIf { status == "unknown" },
        statistics = statistics.toList(),
        objectiveValue = if (unbounded) (if (maximize) "oo" else "(- oo)") else null,
    )
}
