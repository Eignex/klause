package com.eignex.klause.cli.stats

import com.eignex.klause.stats.LpCertifierRouteStats
import com.eignex.klause.stats.LpCertifierStats
import com.eignex.klause.stats.LpContinuationStats
import com.eignex.klause.stats.LpRouteSolveStats
import com.eignex.klause.stats.SolveStats

internal fun StatPairs.addLpStats(stats: SolveStats, bound: LpBoundStat?) {
    val solves = stats.lp.solves.sum
    val node = stats.lp.nodeRoute
    val lagrangian = stats.scheduling.lagrangianPruned.sum
    val energetic = stats.scheduling.energeticPruned.sum
    val splits = stats.lp.componentSplits.sum
    val routed = stats.lp.standalonePasses.sum + stats.lp.componentPasses.sum + stats.lp.rootPasses.sum
    if (solves == 0.0 && stats.lp.nodePasses.sum == 0.0 && routed == 0.0 &&
        lagrangian == 0.0 && energetic == 0.0 && splits == 0.0 &&
        stats.lp.basisVerification.calls == 0L && stats.lp.continuation.calls == 0L && stats.lp.phases.isEmpty()
    ) {
        return
    }

    val pruned = stats.lp.pruned.sum
    val infeasible = stats.lp.infeasible.sum
    addCount("lpSolves", solves)
    addCount("lpPruned", pruned)
    addCount("lpInfeasible", infeasible)
    addCount("lpBoundPruned", pruned - infeasible)
    if (solves > 0.0) {
        this += "lpPruneRate" to round4(pruned / solves)
        this += "lpPivotsPerSolve" to round4(node.pivots.sum / solves)
        addCount("lpWorkPerSolve", node.workOps.sum / solves)
        this += "lpSeededRate" to round4(node.warmStartHits.sum / solves)
        this += "lpRefactorizationsPerSolve" to round4(node.refactorizations.sum / solves)
    }
    addCount("lpFixed", stats.lp.fixed.sum)
    addCount("lpCuts", stats.lp.cuts.sum)
    addCount("lpPivots", node.pivots.sum)
    addCount("lpWorkOps", node.workOps.sum)
    addCount("lpOverheadOps", stats.lp.overheadOps.sum)
    addCount("lpNodePasses", stats.lp.nodePasses.sum)
    if (stats.lp.nodePasses.sum > 0.0) {
        addCount("lpWorkOpsPerNode", node.workOps.sum / stats.lp.nodePasses.sum)
    }
    val routes = listOf(
        "Standalone" to stats.lp.standaloneRoute,
        "Component" to stats.lp.componentRoute,
        "Root" to stats.lp.rootRoute,
    )
    for ((name, route) in routes) appendRouteCostTotals(name, route)
    for ((name, route) in routes) appendRouteSolveStats(name, route)
    if (stats.lp.workAllowanceSpent) this += "lpWorkAllowanceSpent" to "1"
    if (stats.lp.demoted) this += "lpDemoted" to "1"
    if (stats.lp.luMaxFill.max.isFinite()) this += "lpLuMaxFill" to round4(stats.lp.luMaxFill.max)
    if (stats.lp.luMaxDensity.max.isFinite()) this += "lpLuMaxDensity" to round4(stats.lp.luMaxDensity.max)
    if (stats.lp.luMaxDim.max.isFinite() && stats.lp.luMaxDim.max > 0.0) {
        addCount("lpLuMaxDim", stats.lp.luMaxDim.max)
    }
    // Printed only when nonzero: a line appearing at all is the whole signal.
    if (node.singularRefactorizations.sum > 0.0) {
        addCount("lpSingularRefactorizations", node.singularRefactorizations.sum)
    }
    if (node.smallPivotBails.sum > 0.0) {
        addCount("lpSmallPivotBails", node.smallPivotBails.sum)
    }
    if (node.refactorizations.sum > 0.0) {
        appendRefactorizationReasons("", node)
    }
    // Printed whenever any certification happened: a zero decline count is as informative as a nonzero one.
    val certifyAttempts = stats.lp.certified.sum + stats.lp.certifyDeclinedContinuous.sum +
        stats.lp.certifyDeclinedNumeric.sum
    if (certifyAttempts > 0.0) {
        addCount("lpCertified", stats.lp.certified.sum)
        addCount("lpCertifyDeclinedContinuous", stats.lp.certifyDeclinedContinuous.sum)
        addCount("lpCertifyDeclinedNumeric", stats.lp.certifyDeclinedNumeric.sum)
        this += "lpCertifyRate" to round4(stats.lp.certified.sum / certifyAttempts)
        if (stats.lp.certifyMaxRows.max.isFinite()) {
            addCount("lpCertifyMaxRows", stats.lp.certifyMaxRows.max)
        }
    }
    val farkas = stats.lp.farkasReconstructed.sum +
        stats.lp.farkasRounded.sum + stats.lp.farkasNone.sum
    if (farkas > 0.0) {
        addCount("lpFarkasAttempts", farkas)
        addCount("lpFarkasReconstructed", stats.lp.farkasReconstructed.sum)
        addCount("lpFarkasRounded", stats.lp.farkasRounded.sum)
        addCount("lpFarkasNone", stats.lp.farkasNone.sum)
    }
    if (stats.lp.rationalFallbacks.sum > 0.0) {
        addCount("lpRationalFallbacks", stats.lp.rationalFallbacks.sum)
    }
    appendCertifierStats("IntegerCertify", stats.lp.integerCertify)
    appendCertifierStats("SafeObjectiveLowerBound", stats.lp.safeObjectiveLowerBound)
    appendCertifierStats("ExactBasisFeasible", stats.lp.exactBasisFeasible)
    appendCertifierStats("ExactFarkasRay", stats.lp.exactFarkasRay)
    appendCertifierStats("ExactPointFeasible", stats.lp.exactPointFeasible)
    appendCertifierStats("RationalOutcome", stats.lp.rationalOutcome)
    addContinuationStats(stats.lp.continuation)
    for ((phase, metrics) in stats.lp.phases) {
        val prefix = "lpPhase_$phase"
        this += "${prefix}_Calls" to "${metrics.calls}"
        this += "${prefix}_Nanos" to "${metrics.nanos}"
        this += "${prefix}_Work" to "${metrics.work}"
        this += "${prefix}_Pivots" to "${metrics.pivots}"
        this += "${prefix}_Steps" to "${metrics.steps}"
        for ((outcome, count) in metrics.outcomes) this += "${prefix}_$outcome" to "$count"
    }
    val basis = stats.lp.basisVerification
    if (basis.calls > 0L) {
        this += "lpRationalBasisCalls" to "${basis.calls}"
        this += "lpRationalBasisEligible" to "${basis.eligible}"
        this += "lpRationalBasisFactories" to "${basis.factoryCalls}"
        this += "lpRationalBasisBuilds" to "${basis.builds}"
        this += "lpRationalBasisReuse" to "${basis.reuse}"
        this += "lpRationalBasisSolves" to "${basis.solves}"
        this += "lpRationalBasisRestarts" to "${basis.restarts}"
        this += "lpRationalBasisChecks" to "${basis.checks}"
        addWork("lpRationalBasis", basis.work, basis.allocation, basis.declines)
        for ((terminal, count) in basis.terminalDeclines) this += "lpRationalBasisTerminal_$terminal" to "$count"
        for ((route, count) in basis.routes) this += "lpRationalBasisRoute_$route" to "$count"
    }
    if (node.warmStartAttempts.sum > 0.0) {
        appendWarmStartStats("", node)
    }
    if (stats.lp.exactInputAttempts.sum > 0.0) {
        addCount("lpExactInputAttempts", stats.lp.exactInputAttempts.sum)
        addCount("lpExactInputRejections", stats.lp.exactInputRejections.sum)
    }
    if (stats.lp.cutCandidates.sum > 0.0 || stats.lp.cutSelected.sum > 0.0 || stats.lp.cutActive.max.isFinite()) {
        addCount("lpCutCandidates", stats.lp.cutCandidates.sum)
        addCount("lpCutSelected", stats.lp.cutSelected.sum)
        if (stats.lp.cutActive.max.isFinite()) {
            addCount("lpCutActive", stats.lp.cutActive.max)
        }
    }
    if (stats.lp.rootReducedCostFixes.sum > 0.0) {
        addCount("lpRootReducedCostFixes", stats.lp.rootReducedCostFixes.sum)
    }
    if (stats.lp.rootMatrixMinValue.isFinite()) {
        // Full precision: rounding would report a badly scaled matrix's tiny coefficient as zero.
        this += "lpRootMatrixMin" to "${stats.lp.rootMatrixMinValue}"
        this += "lpRootMatrixMax" to "${stats.lp.rootMatrixMaxValue}"
        this += "lpRootRowRatio" to "${stats.lp.rootRowRatio}"
    }
    if (splits > 0.0) {
        addCount("lpComponentSplits", splits)
        addCount("lpComponentBlocksMax", stats.lp.componentBlocks.max)
    }
    addCount("lpBackjumps", stats.lp.backjumps.sum)
    addCount("lpLagrangianPruned", lagrangian)
    addCount("lpEnergeticPruned", energetic)
    this += "lpMs" to "${stats.lp.ms}"
    if (stats.lp.rootBound.isFinite()) {
        this += (bound?.name ?: "lpRootBound") to stats.lp.rootBound.toString()
        if (bound != null) this += "${bound.name}Scale" to bound.scale
    }
}

private fun StatPairs.appendRouteCostTotals(name: String, stats: LpRouteSolveStats) {
    if (!(stats.passes.sum > 0.0)) return
    addCount("lp${name}Passes", stats.passes.sum)
    addCount("lp${name}Pivots", stats.pivots.sum)
    addCount("lp${name}WorkOps", stats.workOps.sum)
}

private fun StatPairs.appendWarmStartStats(name: String, stats: LpRouteSolveStats) {
    val attempts = stats.warmStartAttempts.sum
    val hits = stats.warmStartHits.sum
    addCount("lp${name}WarmStartAttempts", attempts)
    addCount("lp${name}WarmStartHits", hits)
    if (attempts > 0.0) this += "lp${name}WarmStartHitRate" to round4(hits / attempts)
}

private fun StatPairs.appendRefactorizationReasons(name: String, stats: LpRouteSolveStats) {
    addCount("lp${name}RefactorInitial", stats.initialRefactorizations.sum)
    addCount("lp${name}RefactorWarmStart", stats.warmStartRefactorizations.sum)
    addCount("lp${name}RefactorSingularRecovery", stats.singularRecoveryRefactorizations.sum)
    addCount("lp${name}RefactorUpdateLimit", stats.updateLimitRefactorizations.sum)
    addCount("lp${name}RefactorBackendRequested", stats.backendRequestedRefactorizations.sum)
    addCount("lp${name}RefactorReconcileRecovery", stats.reconcileRecoveryRefactorizations.sum)
    addCount("lp${name}RefactorNumericalRecovery", stats.numericalRecoveryRefactorizations.sum)
    addCount("lp${name}RefactorPrimal", stats.primalRefactorizations.sum)
}

private fun StatPairs.appendRouteSolveStats(name: String, stats: LpRouteSolveStats) {
    if (stats.passes.sum == 0.0) return
    appendWarmStartStats(name, stats)
    addCount("lp${name}Refactorizations", stats.refactorizations.sum)
    appendRefactorizationReasons(name, stats)
    addCount("lp${name}SingularRefactorizations", stats.singularRefactorizations.sum)
    addCount("lp${name}SmallPivotBails", stats.smallPivotBails.sum)
}

private fun StatPairs.appendCertifierStats(name: String, stats: LpCertifierStats) {
    appendRouteCertifierStats(name, LpCertifierRouteStats(stats.attempts, stats.successes, stats.declines))
    appendRouteCertifierStats("${name}Node", stats.node)
    appendRouteCertifierStats("${name}Standalone", stats.standalone)
    appendRouteCertifierStats("${name}Component", stats.component)
    appendRouteCertifierStats("${name}Root", stats.root)
}

private fun StatPairs.appendRouteCertifierStats(name: String, stats: LpCertifierRouteStats) {
    addCount("lp${name}Attempts", stats.attempts.sum)
    addCount("lp${name}Successes", stats.successes.sum)
    addCount("lp${name}Declines", stats.declines.sum)
    if (stats.attempts.sum > 0.0) this += "lp${name}SuccessRate" to round4(stats.successes.sum / stats.attempts.sum)
}

private fun StatPairs.addContinuationStats(stats: LpContinuationStats) {
    if (stats.calls == 0L) return
    add("lpContinuationCalls" to "${stats.calls}")
    add("lpContinuationEligible" to "${stats.eligible}")
    add("lpContinuationSuccesses" to "${stats.successes}")
    add("lpContinuationBuilds" to "${stats.builds}")
    add("lpContinuationImports" to "${stats.imports}")
    add("lpContinuationPivots" to "${stats.pivots}")
    add("lpContinuationRepairs" to "${stats.repairs}")
    add("lpContinuationRestarts" to "${stats.restarts}")
    add("lpContinuationResumes" to "${stats.resumes}")
    add("lpContinuationInvalidations" to "${stats.invalidations}")
    add("lpContinuationChecks" to "${stats.checks}")
    addWork("lpContinuation", stats.work, stats.allocation, stats.declines, stats.elapsedNs)
}

private fun StatPairs.addWork(
    prefix: String,
    work: Map<String, Long>,
    allocation: Map<String, Long>,
    declines: Map<String, Long>,
    nanos: Long? = null,
) {
    this += "${prefix}Work" to work.values.sum().toString()
    this += "${prefix}Allocation" to allocation.values.sum().toString()
    if (nanos != null) this += "${prefix}Ns" to nanos.toString()
    for ((phase, count) in work) this += "${prefix}Work_$phase" to "$count"
    for ((phase, count) in allocation) this += "${prefix}Allocation_$phase" to "$count"
    for ((reason, count) in declines) this += "${prefix}Decline_$reason" to "$count"
}
