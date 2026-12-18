package com.eignex.klause.cli.stats

import com.eignex.klause.solver.result.SolveStats

internal fun lsStatPairs(stats: SolveStats, solveTimeMs: Long): List<Pair<String, String>> {
    val moves = stats.ls.moves.sum
    if (stats.run.backend != "ls" && moves == 0.0 && stats.ls.bestResidual == null &&
        stats.ls.phaseNanos.isEmpty() && stats.ls.objectiveScoring.isEmpty()
    ) return emptyList()

    val out = ArrayList<Pair<String, String>>()
    out += "lsMoves" to "${moves.toLong()}"
    out += "lsRestarts" to "${stats.search.restarts.sum.toLong()}"
    out += "lsStalls" to "${stats.ls.stalls.sum.toLong()}"
    if (stats.ls.geometricProposalRuns.sum + stats.ls.geometricProposalDeclines.sum > 0.0) {
        out += "lsGeometricProposalRuns" to "${stats.ls.geometricProposalRuns.sum.toLong()}"
        out += "lsGeometricProposalDeclines" to "${stats.ls.geometricProposalDeclines.sum.toLong()}"
        out += "lsGeometricProposalCandidates" to "${stats.ls.geometricProposalCandidates.sum.toLong()}"
    }
    if (stats.ls.boardRestartChanges.sum + stats.ls.boardRestartDeclines.sum > 0.0) {
        out += "lsBoardRestartChanges" to "${stats.ls.boardRestartChanges.sum.toLong()}"
        out += "lsBoardRestartDeclines" to "${stats.ls.boardRestartDeclines.sum.toLong()}"
    }
    for ((phase, nanos) in stats.ls.phaseNanos.entries.sortedBy { it.key }) {
        out += "lsPhaseNanos.$phase" to nanos.toString()
    }
    for ((outcome, count) in stats.ls.objectiveScoring.entries.sortedBy { it.key }) {
        out += "lsObjectiveScoring.$outcome" to count.toString()
    }
    if (solveTimeMs > 0L) out += "lsMovesPerSec" to round4(moves / (solveTimeMs / 1000.0))
    if (stats.ls.timeToBestMs >= 0L) out += "lsTimeToBest" to round4(stats.ls.timeToBestMs / 1000.0)
    if (stats.ls.incumbentObjective.isFinite()) out += "lsIncumbentObjective" to stats.ls.incumbentObjective.toString()
    if (stats.ls.incumbentViolation.isFinite()) out += "lsIncumbentViolation" to round4(stats.ls.incumbentViolation)
    stats.ls.bestResidual?.let { residual ->
        out += "lsBestResidualViolation" to residual.cost.toString()
        for ((kind, degree) in residual.byKind.entries.sortedBy { it.key }) {
            out += "lsBestResidual.$kind" to degree.toString()
        }
        for (factor in residual.factors) {
            val bools = factor.bools.entries.joinToString(",") { (id, value) -> "b$id:$value" }.ifEmpty { "-" }
            val ints = factor.ints.entries.joinToString(",") { (id, value) -> "i$id:$value" }.ifEmpty { "-" }
            out += "lsBestResidualFactor.${factor.id}" to
                "kind=${factor.kind} degree=${factor.degree} bools=$bools ints=$ints " +
                "omittedBools=${factor.omittedBools} omittedInts=${factor.omittedInts}"
            for ((key, value) in factor.details.entries.sortedBy { it.key }) {
                out += "lsBestResidualFactorDetails.${factor.id}.$key" to value
            }
        }
    }
    val completions = stats.ls.completions.sum.toLong()
    if (completions > 0L) {
        out += "lsCompletions" to "$completions"
        out += "lsCompletionsRefuted" to "${stats.ls.completionsRefuted.sum.toLong()}"
        out += "lsCompletionsUndecided" to "${stats.ls.completionsUndecided.sum.toLong()}"
        val attributed = stats.ls.completionsPrecheckRefuted.sum + stats.ls.completionsProviderRefuted.sum +
            stats.ls.completionsPostcheckRefuted.sum
        if (attributed > 0.0 && attributed == stats.ls.completionsRefuted.sum) {
            out += "lsCompletionsPrecheckRefuted" to "${stats.ls.completionsPrecheckRefuted.sum.toLong()}"
            out += "lsCompletionsProviderRefuted" to "${stats.ls.completionsProviderRefuted.sum.toLong()}"
            out += "lsCompletionsPostcheckRefuted" to "${stats.ls.completionsPostcheckRefuted.sum.toLong()}"
        }
    }
    return out
}
