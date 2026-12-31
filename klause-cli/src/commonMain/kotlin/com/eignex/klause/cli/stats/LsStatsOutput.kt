package com.eignex.klause.cli.stats

import com.eignex.klause.stats.SolveStats

internal fun StatPairs.addLocalSearchStats(stats: SolveStats, solveTimeMs: Long) {
    val moves = stats.ls.moves.sum
    if (stats.run.backend != "ls" && moves == 0.0 && stats.ls.bestResidual == null &&
        stats.ls.phaseNanos.isEmpty() && stats.ls.objectiveScoring.isEmpty()
    ) return

    addCount("lsMoves", moves)
    addCount("lsRestarts", stats.search.restarts.sum)
    addCount("lsStalls", stats.ls.stalls.sum)
    addSorted("lsPhaseNanos.", stats.ls.phaseNanos)
    addSorted("lsObjectiveScoring.", stats.ls.objectiveScoring)
    if (solveTimeMs > 0L) this += "lsMovesPerSec" to round4(moves / (solveTimeMs / 1000.0))
    if (stats.ls.timeToBestMs >= 0L) this += "lsTimeToBest" to round4(stats.ls.timeToBestMs / 1000.0)
    if (stats.ls.incumbentObjective.isFinite()) this += "lsIncumbentObjective" to stats.ls.incumbentObjective.toString()
    if (stats.ls.incumbentViolation.isFinite()) this += "lsIncumbentViolation" to round4(stats.ls.incumbentViolation)
    stats.ls.bestResidual?.let { residual ->
        this += "lsBestResidualViolation" to residual.cost.toString()
        addSorted("lsBestResidual.", residual.byKind)
        for (factor in residual.factors) {
            val bools = factor.bools.entries.joinToString(",") { (id, value) -> "b$id:$value" }.ifEmpty { "-" }
            val ints = factor.ints.entries.joinToString(",") { (id, value) -> "i$id:$value" }.ifEmpty { "-" }
            this += "lsBestResidualFactor.${factor.id}" to
                "kind=${factor.kind} degree=${factor.degree} bools=$bools ints=$ints " +
                "omittedBools=${factor.omittedBools} omittedInts=${factor.omittedInts}"
            addSorted("lsBestResidualFactorDetails.${factor.id}.", factor.details)
        }
    }
    val completions = stats.ls.completions.sum.toLong()
    if (completions > 0L) {
        this += "lsCompletions" to "$completions"
        addCount("lsCompletionsRefuted", stats.ls.completionsRefuted.sum)
        addCount("lsCompletionsUndecided", stats.ls.completionsUndecided.sum)
        val attributed = stats.ls.completionsPrecheckRefuted.sum + stats.ls.completionsProviderRefuted.sum +
            stats.ls.completionsPostcheckRefuted.sum
        if (attributed > 0.0 && attributed == stats.ls.completionsRefuted.sum) {
            addCount("lsCompletionsPrecheckRefuted", stats.ls.completionsPrecheckRefuted.sum)
            addCount("lsCompletionsProviderRefuted", stats.ls.completionsProviderRefuted.sum)
            addCount("lsCompletionsPostcheckRefuted", stats.ls.completionsPostcheckRefuted.sum)
        }
    }
}
