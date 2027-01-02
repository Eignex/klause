package com.eignex.klause.cli.stats

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.AlnsStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import kotlin.math.round

internal typealias StatPairs = MutableList<Pair<String, String>>

@InternalKlauseApi
enum class StatFormat { STANDARD, COMPETITION, SMT, MINIZINC }

@InternalKlauseApi
data class LpBoundStat(val name: String, val scale: String)

@InternalKlauseApi
fun solveStatPairs(
    stats: SolveStats,
    times: RunTimes,
    solutions: Long,
    allowances: List<Pair<String, String>> = emptyList(),
    format: StatFormat = StatFormat.STANDARD,
    bound: LpBoundStat? = null,
): List<Pair<String, String>> = buildList {
    addAll(timeStatPairs(times))
    add("solutions" to solutions.toString())
    addAll(allowances)
    addPresolveStats(stats.presolve)
    val miniZinc = format == StatFormat.MINIZINC
    if (stats.run.backend.isNotEmpty() || format == StatFormat.SMT) {
        // MiniZinc omits complete-search counters for a pure local search.
        if (!miniZinc || stats.search.nodes.sum > 0.0 || stats.search.propagations.sum > 0.0 ||
            stats.run.backend == "backtrack"
        ) {
            addSearchStats(stats, format != StatFormat.COMPETITION)
        }
        addOpenTheoryStats(stats, times.solveMs)
        if (miniZinc) addLocalSearchStats(stats, times.solveMs)
    }
    addLpStats(stats, bound)
    if (!miniZinc) addLocalSearchStats(stats, times.solveMs)
    addPortfolioStats(stats)
}

internal fun StatPairs.addCount(key: String, value: Double) {
    add(key to value.toLong().toString())
}

@InternalKlauseApi
fun StatPairs.addPropagationStats(search: SearchStats, native: Boolean = false) {
    val prefix = if (native) "nativeCpPropagation" else "propagation"
    val root = if (native) "nativeCpRootPropagation" else "rootPropagation"
    addCount("${prefix}Work", search.propagationWork.sum)
    addCount("${root}Work", search.rootPropagationWork.sum)
    this += "${prefix}Ms" to "${search.propagationNanos.sum.toLong() / NANOS_PER_MS}"
    this += "${root}Ms" to "${search.rootPropagationNanos.sum.toLong() / NANOS_PER_MS}"
}

internal fun StatPairs.addSorted(prefix: String, values: Map<String, *>) {
    for ((key, value) in values.entries.sortedBy { it.key }) this += prefix + key to value.toString()
}

private fun StatPairs.addSearchStats(stats: SolveStats, includeLearned: Boolean) {
    addCount("nodes", stats.search.nodes.sum)
    addCount("failures", stats.search.fails.sum)
    addCount("restarts", stats.search.restarts.sum)
    addCount("propagations", stats.search.propagations.sum)
    addPropagationStats(stats.search)
    val ordering = stats.search.valueOrdering
    if (ordering.supportOrders > 0L || ordering.probeOrders > 0L) {
        this += "valueSupportOrders" to "${ordering.supportOrders}"
        this += "valueProbeOrders" to "${ordering.probeOrders}"
        this += "valueProbes" to "${ordering.probes}"
        this += "valueProbeRefutations" to "${ordering.refutations}"
        this += "valueProbeWork" to "${ordering.probeWork}"
        this += "valueProbeCappedOrders" to "${ordering.cappedOrders}"
    }
    for ((key, value) in stats.search.learning) this += "native" + key.replaceFirstChar { it.uppercase() } to "$value"
    val learned = stats.search.learnedClauses.sum
    if (includeLearned) addCount("learned", learned)
    if (learned > 0.0) {
        this += "learnedMeanSize" to round4(stats.search.learnedLiterals.sum / learned)
        this += "learnedMeanLbd" to round4(stats.search.learnedLbd.sum / learned)
    }
    if (includeLearned) addCount("relearned", stats.search.relearned.sum)
    if (stats.search.peakDepth.max.isFinite()) addCount("peakDepth", stats.search.peakDepth.max)
    if (stats.search.rootFixed.max.isFinite()) addCount("rootFixed", stats.search.rootFixed.max)
    stats.search.inprocessProbes.sum.toLong().takeIf { it > 0L }?.let { this += "inprocessProbes" to "$it" }
    stats.search.inprocessVisits.sum.toLong().takeIf { it > 0L }?.let { this += "inprocessVisits" to "$it" }
    stats.search.glueClauses.sum.toLong().takeIf { it > 0L }?.let { this += "glueClauses" to "$it" }
    stats.coreGuided.lowerBound?.let {
        this += "coreGuidedLowerBound" to it.toString()
        this += "coreGuidedCores" to "${stats.coreGuided.cores}"
        this += "coreGuidedLargestCore" to "${stats.coreGuided.largestCore}"
        stats.coreGuided.workLimit?.let { limit -> this += "coreGuidedWorkLimit" to "$limit" }
        stats.coreGuided.activeMillisLimit?.let { limit -> this += "coreGuidedActiveMillisLimit" to "$limit" }
        this += "coreGuidedContinuationGrants" to "${stats.coreGuided.continuationGrants}"
    }
    if (stats.search.clausalPrimalStarts.sum > 0.0) {
        addCount("clausalPrimalStarts", stats.search.clausalPrimalStarts.sum)
        addCount("clausalPrimalTrials", stats.search.clausalPrimalTrials.sum)
        addCount("clausalPrimalModels", stats.search.clausalPrimalModels.sum)
        addCount("clausalPrimalProposals", stats.search.clausalPrimalProposals.sum)
        addCount("clausalPrimalAccepted", stats.search.clausalPrimalAccepted.sum)
        addCount("clausalPrimalRejected", stats.search.clausalPrimalRejected.sum)
        addCount("clausalPrimalInfeasible", stats.search.clausalPrimalInfeasible.sum)
        addCount("clausalPrimalIncomplete", stats.search.clausalPrimalIncomplete.sum)
    }
    addCount("caNotApplicable", stats.ca.notApplicable.sum)
    addCount("caNonAsserting", stats.ca.nonAsserting.sum)
}

private fun StatPairs.addPortfolioStats(stats: SolveStats) {
    val portfolio = stats.portfolio
    portfolio.profile?.let {
        this += "profile" to
            "${it.problemClass} optimizing=${it.optimizing} wide=${it.wide} scheduling=${it.scheduling}"
    }
    portfolio.reseedStaleThreshold?.let { this += "portfolioReseedStaleThreshold" to "$it" }
    this += "portfolioInvocationNs" to "${portfolio.invocationNanos}"
    portfolio.baseSliceWork?.let { this += "portfolioBaseSliceWork" to "$it" }
    portfolio.maxSliceWork?.let { this += "portfolioMaxSliceWork" to "$it" }
    portfolio.sliceGrowth?.let { this += "portfolioSliceGrowth" to "$it" }
    for (arm in portfolio.arms) {
        val credit = arm.credit.entries.joinToString("") { (signal, amount) -> " $signal=${round4(amount)}" }
        val sharing = arm.sharing.channels.entries.joinToString("") { (channel, t) ->
            " share$channel=us:${t.nanos / NANOS_PER_MICRO},out:${t.exported},in:${t.imported},dup:${t.duplicates}"
        }
        this += "arm.${arm.label}" to
            arm.role?.let { "role=$it " }.orEmpty() +
            "segments=${arm.segments} work=${arm.work} ms=${arm.millis} reward=${round4(arm.meanReward)} " +
            "failures=${arm.failures} faults=${arm.faults} maxMs=${arm.maxMillis} " +
            "initMs=${arm.initializationMillis} reseeds=${arm.reseeds}" +
            " initWork=${arm.initializationWork} initCancelled=${arm.initializationCancelled}" +
            "$credit$sharing" + arm.sharing.clauses.entries.sortedBy { it.key }.joinToString("") {
                " clause" + it.key.replaceFirstChar { c -> c.uppercaseChar() } + "=" + it.value
            }
    }
    for (arm in portfolio.arms) {
        for (phase in arm.phases) {
            this += "armPhase.${arm.label}.${phase.phase}" to
                "segments=${phase.segments} work=${phase.work} ns=${phase.nanos} " +
                "checks=${phase.checks} checkNs=${phase.checkingNanos} incumbents=${phase.incumbents} " +
                "closures=${phase.closures} initNs=${phase.initializationNanos} initWork=${phase.initializationWork} " +
                "preparationNs=${phase.preparationNanos}" + phase.credit.entries.joinToString("") {
                    " ${it.key}=${round4(it.value)}"
                }
        }
    }
    for (arm in portfolio.arms) {
        val life = arm.lifecycle
        this += "armLifecycle.${arm.label}" to
            "createdNs=${life.createdNanos} constructionNs=${life.constructionNanos} " +
            "firstQueryNs=${life.firstQueryNanos} availableNs=${life.incumbentAvailableNanos} " +
            "readNs=${life.incumbentReadNanos} importedNs=${life.incumbentImportedNanos} " +
            "consumedNs=${life.incumbentConsumedNanos} retiredNs=${life.retiredNanos} " +
            "retirementNs=${life.retirementNanos} activeNs=${life.activeNanos} reads=${life.incumbentReads} " +
            "imports=${life.incumbentImports} uses=${life.incumbentUses}"
    }
    for (arm in portfolio.arms) {
        arm.failure?.let {
            this += "armFailure.${arm.label}" to
                """{"armId":${it.armId},"phase":${diagnosticString(it.phase)},"segment":${it.segment},""" +
                """"work":${it.work},"type":${diagnosticString(it.type)},""" +
                """"message":${it.message?.let(::diagnosticString) ?: "null"},"trace":${diagnosticString(it.trace)}}"""
        }
    }
    val alns = stats.alns
    if (alns == AlnsStats()) return
    this += "alnsBootstrapCpNodes" to "${alns.bootstrapCpNodes}"
    this += "alnsBootstrapLsMoves" to "${alns.bootstrapLsMoves}"
    this += "alnsRepairCpNodes" to "${alns.repairCpNodes}"
    this += "alnsRepairLsMoves" to "${alns.repairLsMoves}"
    this += "alnsOuterAllowance" to "${alns.outerAllowance}"
    this += "alnsBootstrapCpMillis" to "${alns.bootstrapCpMillis}"
    this += "alnsBootstrapLsMillis" to "${alns.bootstrapLsMillis}"
    this += "alnsRepairMillis" to "${alns.repairMillis}"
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

private const val NANOS_PER_MS = 1_000_000L
private const val NANOS_PER_MICRO = 1_000L

@InternalKlauseApi
fun printStatPairs(prefix: String, pairs: List<Pair<String, String>>) {
    for ((k, v) in pairs) println("$prefix $k=$v")
}

internal fun round4(x: Double): String {
    val r = round(x * 10000.0) / 10000.0
    return if (r == r.toLong().toDouble()) "${r.toLong()}" else "$r"
}

@InternalKlauseApi
fun nodeBudgetStatPairs(budget: NodeBudget?): List<Pair<String, String>> {
    if (budget == null) return emptyList()
    val spent = budget.spent
    return listOf(
        "nodeBudgetLimit" to budget.limit.toString(),
        "nodeBudgetSpent" to spent.toString(),
        "nodeBudgetRemaining" to (budget.limit - spent).coerceAtLeast(0L).toString(),
    )
}
