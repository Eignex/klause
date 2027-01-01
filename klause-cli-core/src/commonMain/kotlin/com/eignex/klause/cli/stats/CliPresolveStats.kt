package com.eignex.klause.cli.stats

import com.eignex.klause.stats.PresolveEffortStats
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.stats.PresolveStats
import com.eignex.util.process.printErrorLine

internal fun StatPairs.addPresolveStats(p: PresolveStats?) {
    if (p == null) return
    if (p.passes.isEmpty() && p.constraintsRemoved == 0 && !p.infeasible && p.effort == null &&
        p.modelSignature == null && p.components == null
    ) return
    p.components?.let { components ->
        components.blocks?.let { this += "presolveComponentCount" to "$it" }
        this += "presolveComponentDetectionWork" to "${components.detectionWork}"
        if (components.outcomes.isNotEmpty()) {
            this += "componentOutcomes" to components.outcomes.joinToString(",")
        }
    }
    p.effort?.let { e ->
        this += "presolveEmphasis" to e.emphasis
        this += "presolveAbortFraction" to "${e.abortFraction}"
        this += "presolveMaxRounds" to "${e.maxRounds}"
        this += "presolveProbeBudgetPerVar" to "${e.probeBudgetPerVar}"
        this += "presolveProbeTotalBudget" to "${e.probeTotalBudget}"
        this += "presolvePreparationMs" to "${e.elapsed.inWholeMilliseconds}"
        e.work?.let { this += "presolveWork" to "$it" }
        e.allowance?.let { this += "presolveWorkAllowance" to "$it" }
        e.rounds?.let { this += "presolveRoundEntries" to "$it" }
        e.probeCalls?.let { this += "presolveProbeCalls" to "$it" }
        e.rootConstructionEntries?.let { this += "presolveRootConstructionEntries" to "$it" }
        e.rootPropagationWork?.let { this += "presolveRootPropagationWork" to "$it" }
        addLedger(e)
        addSorted("presolveCalls_", e.passCalls)
    }
    if (p.passes.isNotEmpty()) this += "presolvePasses" to p.passes.joinToString(",")
    if (p.constraintsRemoved != 0) this += "presolveConstraintsRemoved" to "${p.constraintsRemoved}"
    if (p.infeasible) this += "presolveInfeasible" to "true"
    if (p.componentProofRefuted) this += "presolveComponentProofRefuted" to "true"
    // Broken out so the LP harvest reads apart from the net counts above.
    p.lpHarvest?.let { lp ->
        if (lp.skipped) this += "lpHarvestSkipped" to "true"
        if (lp.rootInfeasible) this += "lpHarvestRootInfeasible" to "true"
        if (lp.boundsShaved != 0) this += "lpHarvestBoundsShaved" to "${lp.boundsShaved}"
        if (lp.objectiveLbRaised) this += "lpHarvestObjectiveLb" to "true"
        if (lp.constraintsRemoved != 0) this += "lpHarvestConstraintsRemoved" to "${lp.constraintsRemoved}"
        if (lp.equalitiesAdded != 0) this += "lpHarvestEqualitiesAdded" to "${lp.equalitiesAdded}"
        if (lp.relaxationNnz != 0) this += "lpHarvestRelaxationNnz" to "${lp.relaxationNnz}"
    }
    for ((component, digest) in p.componentSignatures()) {
        val statKey = when {
            component == "presolvedModel" -> "presolvedModelSignature"
            component == "presolveOutcomes" -> "presolveOutcomesSignature"
            component == "presolveCharges" -> "presolveChargesSignature"
            component.startsWith("presolve.pass.") ->
                "presolvePassSignature_${component.removePrefix("presolve.pass.")}"
            component.startsWith("presolve.stage.") ->
                "presolveStageSignature_${component.removePrefix("presolve.stage.")}"
            else -> continue
        }
        this += statKey to digest
    }
}

private fun StatPairs.addLedger(effort: PresolveEffortStats) {
    add("presolveInvocationWork" to "${effort.invocations.sumOf { it.work }}")
    add("presolveStageWork" to "${effort.preparationStages.sumOf { it.work }}")
    effort.unattributedWork?.let { add("presolveUnattributedWork" to "$it") }
    effort.entrySizeVisits?.let { add("presolveEntrySizeVisits" to "$it") }
    add("presolveInvocationNativeWork" to "${effort.invocations.sumOf { it.nativeWork }}")
    add("presolveStageNativeWork" to "${effort.preparationStages.sumOf { it.nativeWork }}")
    val invocations = effort.invocations.groupBy { "${it.lane}_${it.pass}_${it.outcome}" }.entries.sortedBy { it.key }
    for ((key, calls) in invocations) {
        val prefix = "presolveInvocation_${key}_"
        add(prefix + "Calls" to "${calls.size}")
        add(prefix + "Ns" to "${calls.sumOf { it.elapsed.inWholeNanoseconds }}")
        add(prefix + "Work" to "${calls.sumOf { it.work }}")
        add(prefix + "RebuildWork" to "${calls.sumOf { it.rebuildWork }}")
        add(prefix + "NativeWork" to "${calls.sumOf { it.nativeWork }}")
        add(prefix + "NarrowedColumns" to "${calls.sumOf { it.narrowedColumns.toLong() }}")
        add(prefix + "FixedColumns" to "${calls.sumOf { it.fixedColumns.toLong() }}")
        add(prefix + "RowVisits" to "${calls.sumOf { it.rowVisits }}")
        for (metric in calls.flatMap { it.matrixAnalysis.keys }.distinct()) {
            add("matrixAnalysis_${key}_$metric" to "${calls.sumOf { it.matrixAnalysis[metric] ?: 0L }}")
        }
        addSizes(prefix + "Input", calls.map { it.input })
        addSizes(prefix + "Output", calls.map { it.output })
    }
    val stages = effort.preparationStages.groupBy { "${it.lane}_${it.stage}_${it.outcome}" }.entries.sortedBy { it.key }
    for ((key, calls) in stages) {
        val prefix = "presolveStage_${key}_"
        add(prefix + "Calls" to "${calls.size}")
        add(prefix + "Ns" to "${calls.sumOf { it.elapsed.inWholeNanoseconds }}")
        add(prefix + "Work" to "${calls.sumOf { it.work }}")
        add(prefix + "NativeWork" to "${calls.sumOf { it.nativeWork }}")
        addSizes(prefix + "Input", calls.map { it.input })
        addSizes(prefix + "Output", calls.map { it.output })
    }
}

private fun StatPairs.addSizes(prefix: String, sizes: List<PresolveSizeStats>) {
    add(prefix + "Factors" to "${sizes.sumOf { it.factors.toLong() }}")
    add(prefix + "Booleans" to "${sizes.sumOf { it.booleans.toLong() }}")
    add(prefix + "Integers" to "${sizes.sumOf { it.integers.toLong() }}")
    add(prefix + "Reals" to "${sizes.sumOf { it.reals.toLong() }}")
    val observed = sizes.mapNotNull { it.occurrences }
    add(prefix + "OccurrenceCalls" to "${observed.size}")
    if (observed.isNotEmpty()) add(prefix + "Occurrences" to "${observed.sum()}")
}

internal fun printPresolveDiagnostics(stats: PresolveStats?, emit: (String) -> Unit = ::printErrorLine) {
    val pairs = buildList { addPresolveStats(stats) }
    for ((key, value) in pairs) emit("  $key=$value")
}
