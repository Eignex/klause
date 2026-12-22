package com.eignex.klause.cli.stats

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.solver.result.AlnsStats
import com.eignex.klause.solver.result.LpContinuationStats
import com.eignex.klause.solver.result.SolveStats
import kotlin.math.round

internal fun solveStatPairs(
    stats: SolveStats,
    solveTimeMs: Long,
    solutions: Long,
    allowances: List<Pair<String, String>> = emptyList(),
    includeSearch: Boolean = stats.run.backend.isNotEmpty(),
    keepStat: (String) -> Boolean = { true },
    lpStatistics: (SolveStats) -> List<Pair<String, String>> = ::lpStatPairs,
): List<Pair<String, String>> = buildList {
    add("solveTime" to (solveTimeMs / 1000.0).toString())
    add("solutions" to solutions.toString())
    addAll(allowances)
    // Presolve and LP work can precede backend selection.
    addAll(presolveStatPairs(stats))
    if (includeSearch) {
        searchStatPairs(stats).filterTo(this) { (key, _) -> keepStat(key) }
        addAll(caStatPairs(stats))
        openTheoryStatPairs(stats, solveTimeMs).filterTo(this) { (key, _) -> keepStat(key) }
    }
    addAll(lpStatistics(stats))
    addAll(lsStatPairs(stats, solveTimeMs))
    addAll(portfolioStatPairs(stats))
}

// Modes that emit a subset filter by key at the call site, so the group order lives in one place.
internal fun searchStatPairs(stats: SolveStats): List<Pair<String, String>> {
    val out = ArrayList<Pair<String, String>>()
    out += "nodes" to "${stats.search.nodes.sum.toLong()}"
    out += "failures" to "${stats.search.fails.sum.toLong()}"
    out += "restarts" to "${stats.search.restarts.sum.toLong()}"
    out += "propagations" to "${stats.search.propagations.sum.toLong()}"
    out += "propagationWork" to "${stats.search.propagationWork.sum.toLong()}"
    out += "rootPropagationWork" to "${stats.search.rootPropagationWork.sum.toLong()}"
    out += "propagationMs" to "${stats.search.propagationNanos.sum.toLong() / 1_000_000L}"
    out += "rootPropagationMs" to "${stats.search.rootPropagationNanos.sum.toLong() / 1_000_000L}"
    val ordering = stats.search.valueOrdering
    if (ordering.supportOrders > 0L || ordering.probeOrders > 0L) {
        out += "valueSupportOrders" to "${ordering.supportOrders}"
        out += "valueProbeOrders" to "${ordering.probeOrders}"
        out += "valueProbes" to "${ordering.probes}"
        out += "valueProbeRefutations" to "${ordering.refutations}"
        out += "valueProbeWork" to "${ordering.probeWork}"
        out += "valueProbeCappedOrders" to "${ordering.cappedOrders}"
    }
    for ((key, value) in stats.search.learning) out += "native" + key.replaceFirstChar { it.uppercase() } to "$value"
    val learned = stats.search.learnedClauses.sum
    out += "learned" to "${learned.toLong()}"
    if (learned > 0.0) {
        out += "learnedMeanSize" to round4(stats.search.learnedLiterals.sum / learned)
        out += "learnedMeanLbd" to round4(stats.search.learnedLbd.sum / learned)
    }
    out += "relearned" to "${stats.search.relearned.sum.toLong()}"
    if (stats.search.peakDepth.max.isFinite()) out += "peakDepth" to "${stats.search.peakDepth.max.toLong()}"
    if (stats.search.rootFixed.max.isFinite()) out += "rootFixed" to "${stats.search.rootFixed.max.toLong()}"
    stats.search.inprocessProbes.sum.toLong().takeIf { it > 0L }?.let { out += "inprocessProbes" to "$it" }
    stats.search.inprocessVisits.sum.toLong().takeIf { it > 0L }?.let { out += "inprocessVisits" to "$it" }
    stats.search.glueClauses.sum.toLong().takeIf { it > 0L }?.let { out += "glueClauses" to "$it" }
    stats.coreGuided.lowerBound?.let {
        out += "coreGuidedLowerBound" to it.toString()
        out += "coreGuidedCores" to "${stats.coreGuided.cores}"
        out += "coreGuidedLargestCore" to "${stats.coreGuided.largestCore}"
        stats.coreGuided.workLimit?.let { limit -> out += "coreGuidedWorkLimit" to "$limit" }
        stats.coreGuided.activeMillisLimit?.let { limit -> out += "coreGuidedActiveMillisLimit" to "$limit" }
        out += "coreGuidedContinuationGrants" to "${stats.coreGuided.continuationGrants}"
    }
    if (stats.search.clausalPrimalStarts.sum > 0.0) {
        out += "clausalPrimalStarts" to "${stats.search.clausalPrimalStarts.sum.toLong()}"
        out += "clausalPrimalTrials" to "${stats.search.clausalPrimalTrials.sum.toLong()}"
        out += "clausalPrimalModels" to "${stats.search.clausalPrimalModels.sum.toLong()}"
        out += "clausalPrimalProposals" to "${stats.search.clausalPrimalProposals.sum.toLong()}"
        out += "clausalPrimalAccepted" to "${stats.search.clausalPrimalAccepted.sum.toLong()}"
        out += "clausalPrimalRejected" to "${stats.search.clausalPrimalRejected.sum.toLong()}"
        out += "clausalPrimalInfeasible" to "${stats.search.clausalPrimalInfeasible.sum.toLong()}"
        out += "clausalPrimalIncomplete" to "${stats.search.clausalPrimalIncomplete.sum.toLong()}"
    }
    return out
}

// Empty outside a sequential portfolio.
internal fun portfolioStatPairs(stats: SolveStats): List<Pair<String, String>> {
    val profile = stats.portfolio.profile?.let {
        "profile" to "${it.problemClass} optimizing=${it.optimizing} wide=${it.wide} scheduling=${it.scheduling}"
    }
    val reseeding = stats.portfolio.reseedStaleThreshold?.let { "portfolioReseedStaleThreshold" to "$it" }
    val slices = listOfNotNull(
        "portfolioInvocationNs" to "${stats.portfolio.invocationNanos}",
        stats.portfolio.baseSliceWork?.let { "portfolioBaseSliceWork" to "$it" },
        stats.portfolio.maxSliceWork?.let { "portfolioMaxSliceWork" to "$it" },
        stats.portfolio.sliceGrowth?.let { "portfolioSliceGrowth" to "$it" },
    )
    val proofs = stats.portfolio.booleanProof.flatMapIndexed { index, proof ->
        listOfNotNull(
            "booleanProof.$index.tasks" to "${proof.tasks}",
            "booleanProof.$index.nativeRefutations" to "${proof.nativeRefutations}",
            "booleanProof.$index.probeSegments" to "${proof.probeSegments}",
            "booleanProof.$index.retainedProbes" to "${proof.retainedProbes}",
            "booleanProof.$index.probeWork" to "${proof.probeWork}",
            "booleanProof.$index.workerWork" to "${proof.workerWork}",
            proof.decline?.let { "booleanProof.$index.decline" to it },
        )
    }
    val schedule = stats.portfolio.arms.map { arm ->
        val credit = arm.credit.entries.joinToString("") { (signal, amount) -> " $signal=${round4(amount)}" }
        val sharing = arm.sharing.channels.entries.joinToString("") { (channel, t) ->
            " share$channel=us:${t.nanos / NANOS_PER_MICRO},out:${t.exported},in:${t.imported},dup:${t.duplicates}"
        }
        "arm.${arm.label}" to
            arm.role?.let { "role=$it " }.orEmpty() +
            "segments=${arm.segments} work=${arm.work} ms=${arm.millis} reward=${round4(arm.meanReward)} " +
            "failures=${arm.failures} faults=${arm.faults} maxMs=${arm.maxMillis} " +
            "initMs=${arm.initializationMillis} reseeds=${arm.reseeds}" +
            " initWork=${arm.initializationWork} initCancelled=${arm.initializationCancelled}" +
            "$credit$sharing" + arm.sharing.clauses.entries.sortedBy { it.key }.joinToString("") {
                " clause" + it.key.replaceFirstChar { c -> c.uppercaseChar() } + "=" + it.value
            }
    }
    val failures = stats.portfolio.arms.mapNotNull { arm ->
        arm.failure?.let {
            "armFailure.${arm.label}" to
                """{"armId":${it.armId},"phase":${diagnosticString(it.phase)},"segment":${it.segment},""" +
                """"work":${it.work},"type":${diagnosticString(it.type)},""" +
                """"message":${it.message?.let(::diagnosticString) ?: "null"},"trace":${diagnosticString(it.trace)}}"""
        }
    }
    val phases = stats.portfolio.arms.flatMap { arm ->
        arm.phases.map { phase ->
            "armPhase.${arm.label}.${phase.phase}" to
                "segments=${phase.segments} work=${phase.work} ns=${phase.nanos} " +
                "checks=${phase.checks} checkNs=${phase.checkingNanos} incumbents=${phase.incumbents} " +
                "closures=${phase.closures} initNs=${phase.initializationNanos} initWork=${phase.initializationWork} " +
                "preparationNs=${phase.preparationNanos}" + phase.credit.entries.joinToString("") {
                    " ${it.key}=${round4(it.value)}"
                }
        }
    }
    val lifecycle = stats.portfolio.arms.map { arm ->
        val life = arm.lifecycle
        "armLifecycle.${arm.label}" to
            "createdNs=${life.createdNanos} constructionNs=${life.constructionNanos} " +
            "firstQueryNs=${life.firstQueryNanos} availableNs=${life.incumbentAvailableNanos} " +
            "readNs=${life.incumbentReadNanos} importedNs=${life.incumbentImportedNanos} " +
            "consumedNs=${life.incumbentConsumedNanos} retiredNs=${life.retiredNanos} " +
            "retirementNs=${life.retirementNanos} activeNs=${life.activeNanos} reads=${life.incumbentReads} " +
            "imports=${life.incumbentImports} uses=${life.incumbentUses}"
    }
    val alns = stats.alns
    val inner = if (alns == AlnsStats()) emptyList() else listOf(
        "alnsBootstrapCpNodes" to "${alns.bootstrapCpNodes}",
        "alnsBootstrapLsMoves" to "${alns.bootstrapLsMoves}",
        "alnsRepairCpNodes" to "${alns.repairCpNodes}",
        "alnsRepairLsMoves" to "${alns.repairLsMoves}",
        "alnsOuterAllowance" to "${alns.outerAllowance}",
        "alnsBootstrapCpMillis" to "${alns.bootstrapCpMillis}",
        "alnsBootstrapLsMillis" to "${alns.bootstrapLsMillis}",
        "alnsRepairMillis" to "${alns.repairMillis}",
    )
    return listOfNotNull(profile, reseeding) + slices + proofs + schedule + phases + lifecycle +
        failures + inner
}

private fun diagnosticString(value: String): String = buildString {
    append('"')
    for (char in value) {
        when (char) {
            '"' -> append("\\\"")

            '\\' -> append("\\\\")

            in '\u0000'..'\u001f', '\u007f', '\u2028', '\u2029' -> {
                append("\\u")
                append(char.code.toString(16).padStart(4, '0'))
            }

            else -> append(char)
        }
    }
    append('"')
}

private const val NANOS_PER_MICRO = 1_000L

internal fun caStatPairs(stats: SolveStats): List<Pair<String, String>> = listOf(
    "caNotApplicable" to "${stats.ca.notApplicable.sum.toLong()}",
    "caNonAsserting" to "${stats.ca.nonAsserting.sum.toLong()}",
)

internal fun printStatPairs(prefix: String, pairs: List<Pair<String, String>>) {
    for ((k, v) in pairs) println("$prefix $k=$v")
}

internal fun round4(x: Double): String {
    val r = round(x * 10000.0) / 10000.0
    return if (r == r.toLong().toDouble()) "${r.toLong()}" else "$r"
}

internal fun continuationStatPairs(prefix: String, stats: LpContinuationStats): List<Pair<String, String>> {
    if (stats.calls == 0L) return emptyList()
    return buildList {
        val key = "${prefix}Continuation"
        add("${key}Calls" to "${stats.calls}")
        add("${key}Eligible" to "${stats.eligible}")
        add("${key}Successes" to "${stats.successes}")
        add("${key}Builds" to "${stats.builds}")
        add("${key}Imports" to "${stats.imports}")
        add("${key}Pivots" to "${stats.pivots}")
        add("${key}Repairs" to "${stats.repairs}")
        add("${key}Restarts" to "${stats.restarts}")
        add("${key}Resumes" to "${stats.resumes}")
        add("${key}Invalidations" to "${stats.invalidations}")
        add("${key}Checks" to "${stats.checks}")
        add("${key}Work" to "${stats.work.values.sum()}")
        add("${key}Allocation" to "${stats.allocation.values.sum()}")
        add("${key}Ns" to "${stats.elapsedNs}")
        for ((phase, value) in stats.work) add("${key}Work_$phase" to "$value")
        for ((phase, value) in stats.allocation) add("${key}Allocation_$phase" to "$value")
        for ((terminal, value) in stats.declines) add("${key}Decline_$terminal" to "$value")
    }
}

internal fun nodeBudgetStatPairs(budget: NodeBudget?): List<Pair<String, String>> {
    if (budget == null) return emptyList()
    val spent = budget.spent
    return listOf(
        "nodeBudgetLimit" to budget.limit.toString(),
        "nodeBudgetSpent" to spent.toString(),
        "nodeBudgetRemaining" to (budget.limit - spent).coerceAtLeast(0L).toString(),
    )
}
