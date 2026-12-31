package com.eignex.klause.cli.mode

import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.output.arithmeticObjectiveText
import com.eignex.klause.cli.output.objectiveBoundFields
import com.eignex.klause.cli.output.softVerdictCause
import com.eignex.klause.cli.output.sourceQualified
import com.eignex.klause.cli.output.unattainedStatus
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.cli.stats.solveStatPairs
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.smtlib.SmtSessionModel
import com.eignex.klause.formats.smtlib.SmtSessionResult
import com.eignex.klause.formats.smtlib.smtObjectiveText
import com.eignex.klause.formats.smtlib.smtSymbolicTerm
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction

private fun smtObjective(objective: SourceValue): String = when (objective) {
    is SourceValue.Algebraic -> smtObjectiveText(objective.value)
    is SourceValue.Symbolic -> smtSymbolicTerm(objective.value)
    else -> arithmeticObjectiveText(objective)
}

internal class SmtSessionOutput(
    private val interpretation: () -> SmtSessionModel? = { null },
    private val objective: () -> BigFraction? = { null },
    private val emitStatistics: Boolean = true,
) : OutputProtocol {
    private val observations = ArrayList<String>()
    private val statistics = ArrayList<Pair<String, String>>()
    private var witnessed = false
    private var status = "unknown"
    private var reason: String? = null
    private var optimize = false
    private var maximize = false
    private var objectiveValue: String? = null
    private var linearLimit: String? = null
    private var quadraticLimit: String? = null

    fun qualified(semantics: EffectiveSourceSemantics?): OutputProtocol =
        sourceQualified(semantics, ";", observations::add)

    override fun begin(optimize: Boolean, maximize: Boolean) {
        this.optimize = optimize
        this.maximize = maximize
    }

    override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
        witnessed = true
        (this.objective() ?: continuousObjective ?: objective)?.let { observations += "objective=$it" }
    }

    override fun onExactSolution(rendered: String, objective: BigFraction) {
        witnessed = true
        observations += "objective=${this.objective() ?: objective}"
    }

    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
        witnessed = true
        if (optimize) observations += "objective=${smtObjective(objective)}"
        return true
    }

    override fun onQuadraticResult(result: QuadraticOptimizationResult) {
        quadraticLimit = (result as? QuadraticOptimizationResult.UnattainedLimit)?.sense?.unattainedStatus
        val bound = when (result) {
            is QuadraticOptimizationResult.Optimal -> result.bound
            is QuadraticOptimizationResult.UnattainedLimit -> result.bound
            is QuadraticOptimizationResult.BestFound -> result.bound
            is QuadraticOptimizationResult.Unknown -> result.bound
            else -> null
        }
        bound?.let { observations += objectiveBoundFields(result.sense, smtObjectiveText(it.value), it.strict) }
    }

    override fun onLinearResult(result: LinearOptimizationResult) {
        val sense = result.scope.objective?.sense
        val claim = result.terminal?.claim
        linearLimit = if (claim is SourceClaim.Limit) sense.unattainedStatus else null
        val bound = when (claim) {
            is SourceClaim.Optimal -> SourceClaim.Bound(claim.value)
            is SourceClaim.Limit -> SourceClaim.Bound(claim.value, strict = true)
            else -> result.bound?.claim as? SourceClaim.Bound
        } ?: return
        observations += objectiveBoundFields(sense, smtObjective(bound.value), bound.strict)
    }

    override fun onVerdictContext(context: VerdictContext) {
        reason = context.softVerdictCause()
    }

    override fun onComplete(verdict: Verdict) {
        status = when (verdict) {
            Verdict.UNSATISFIABLE -> "unsat"
            Verdict.UNKNOWN -> "unknown"
            else -> "sat"
        }
        if (optimize) {
            if (verdict == Verdict.UNBOUNDED) objectiveValue = if (maximize) "oo" else "(- oo)"
            observations += "optimizationStatus=${linearLimit ?: quadraticLimit ?: verdict.label}"
        }
        if (status == "unknown") reason?.let(observations::add)
    }

    override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) {
        onAllowanceStatistics(solveStatPairs(stats, times, solutions, includeSearch = true))
    }
    override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {
        statistics += pairs
        if (emitStatistics) pairs.forEach { (key, value) -> observations += "$key=$value" }
    }
    override fun onImprovement(arm: String, objective: Long, continuousObjective: Double?, elapsedMs: Long) {
        if (emitStatistics) observations += "arm=$arm objective=${continuousObjective ?: objective} time=$elapsedMs"
    }
    override fun onImprovement(arm: String, objective: BigFraction, elapsedMs: Long) {
        if (emitStatistics) observations += "arm=$arm objective=$objective time=$elapsedMs"
    }
    fun result(): SmtSessionResult = SmtSessionResult(
        status = status,
        model = interpretation().takeIf { witnessed && status != "unsat" },
        reasonUnknown = reason?.takeIf { status == "unknown" },
        statistics = statistics.toList(),
        observations = observations,
        objectiveValue = objectiveValue,
    )
}
