package com.eignex.klause.cli.stats

import com.eignex.klause.solver.result.LpCertifierRouteStats
import com.eignex.klause.solver.result.LpCertifierStats
import com.eignex.klause.solver.result.LpRouteSolveStats
import com.eignex.klause.solver.result.SolveStats

// Empty when no LP-family technique ran.
internal fun lpStatPairs(stats: SolveStats): List<Pair<String, String>> {
    val solves = stats.lp.solves.sum
    val lagrangian = stats.scheduling.lagrangianPruned.sum
    val energetic = stats.scheduling.energeticPruned.sum
    val splits = stats.lp.componentSplits.sum
    val routed = stats.lp.standalonePasses.sum + stats.lp.componentPasses.sum + stats.lp.rootPasses.sum
    if (solves == 0.0 && stats.lp.nodePasses.sum == 0.0 && routed == 0.0 &&
        lagrangian == 0.0 && energetic == 0.0 && splits == 0.0 &&
        stats.lp.basisVerification.calls == 0L && stats.lp.continuation.calls == 0L && stats.lp.phases.isEmpty() &&
        stats.lp.sparseTrial.isEmpty()
    ) {
        return emptyList()
    }

    val pruned = stats.lp.pruned.sum
    val infeasible = stats.lp.infeasible.sum
    val out = ArrayList<Pair<String, String>>()
    for ((key, value) in stats.lp.sparseTrial) out += "lpSparse$key" to "$value"
    out += "lpSolves" to "${solves.toLong()}"
    out += "lpPruned" to "${pruned.toLong()}"
    out += "lpInfeasible" to "${infeasible.toLong()}"
    out += "lpBoundPruned" to "${(pruned - infeasible).toLong()}"
    if (solves > 0.0) {
        out += "lpPruneRate" to round4(pruned / solves)
        out += "lpPivotsPerSolve" to round4(stats.lp.pivots.sum / solves)
        out += "lpWorkPerSolve" to "${(stats.lp.workOps.sum / solves).toLong()}"
        out += "lpSeededRate" to round4(stats.lp.seeded.sum / solves)
        out += "lpRefactorizationsPerSolve" to round4(stats.lp.refactorizations.sum / solves)
    }
    out += "lpFixed" to "${stats.lp.fixed.sum.toLong()}"
    out += "lpCuts" to "${stats.lp.cuts.sum.toLong()}"
    out += "lpPivots" to "${stats.lp.pivots.sum.toLong()}"
    out += "lpWorkOps" to "${stats.lp.workOps.sum.toLong()}"
    out += "lpOverheadOps" to "${stats.lp.overheadOps.sum.toLong()}"
    out += "lpNodePasses" to "${stats.lp.nodePasses.sum.toLong()}"
    if (stats.lp.nodePasses.sum > 0.0) {
        out += "lpWorkOpsPerNode" to "${(stats.lp.workOps.sum / stats.lp.nodePasses.sum).toLong()}"
    }
    appendRouteCostTotals(out, "Standalone", stats.lp.standalonePasses.sum,
        stats.lp.standalonePivots.sum, stats.lp.standaloneWorkOps.sum)
    appendRouteCostTotals(out, "Component", stats.lp.componentPasses.sum,
        stats.lp.componentPivots.sum, stats.lp.componentWorkOps.sum)
    appendRouteCostTotals(out, "Root", stats.lp.rootPasses.sum,
        stats.lp.rootPivots.sum, stats.lp.rootWorkOps.sum)
    appendRouteSolveStats(out, "Standalone", stats.lp.standaloneRoute)
    appendRouteSolveStats(out, "Component", stats.lp.componentRoute)
    appendRouteSolveStats(out, "Root", stats.lp.rootRoute)
    if (stats.lp.workAllowanceSpent) out += "lpWorkAllowanceSpent" to "1"
    if (stats.lp.demoted) out += "lpDemoted" to "1"
    if (stats.lp.luMaxFill.max.isFinite()) out += "lpLuMaxFill" to round4(stats.lp.luMaxFill.max)
    if (stats.lp.luMaxDensity.max.isFinite()) out += "lpLuMaxDensity" to round4(stats.lp.luMaxDensity.max)
    if (stats.lp.luMaxDim.max.isFinite() && stats.lp.luMaxDim.max > 0.0) {
        out += "lpLuMaxDim" to "${stats.lp.luMaxDim.max.toLong()}"
    }
    // Printed only when nonzero: a line appearing at all is the whole signal.
    if (stats.lp.singularRefactorizations.sum > 0.0) {
        out += "lpSingularRefactorizations" to "${stats.lp.singularRefactorizations.sum.toLong()}"
    }
    if (stats.lp.smallPivotBails.sum > 0.0) {
        out += "lpSmallPivotBails" to "${stats.lp.smallPivotBails.sum.toLong()}"
    }
    if (stats.lp.refactorizations.sum > 0.0) {
        appendRefactorizationReasons(out, "", LpRouteSolveStats(
            initialRefactorizations = stats.lp.initialRefactorizations,
            warmStartRefactorizations = stats.lp.warmStartRefactorizations,
            singularRecoveryRefactorizations = stats.lp.singularRecoveryRefactorizations,
            updateLimitRefactorizations = stats.lp.updateLimitRefactorizations,
            backendRequestedRefactorizations = stats.lp.backendRequestedRefactorizations,
            reconcileRecoveryRefactorizations = stats.lp.reconcileRecoveryRefactorizations,
            numericalRecoveryRefactorizations = stats.lp.numericalRecoveryRefactorizations,
            primalRefactorizations = stats.lp.primalRefactorizations,
        ))
    }
    // Printed whenever any certification happened: a zero decline count is as informative as a nonzero one.
    val certifyAttempts = stats.lp.certified.sum + stats.lp.certifyDeclinedContinuous.sum +
        stats.lp.certifyDeclinedNumeric.sum
    if (certifyAttempts > 0.0) {
        out += "lpCertified" to "${stats.lp.certified.sum.toLong()}"
        out += "lpCertifyDeclinedContinuous" to "${stats.lp.certifyDeclinedContinuous.sum.toLong()}"
        out += "lpCertifyDeclinedNumeric" to "${stats.lp.certifyDeclinedNumeric.sum.toLong()}"
        out += "lpCertifyRate" to round4(stats.lp.certified.sum / certifyAttempts)
        if (stats.lp.certifyMaxRows.max.isFinite()) {
            out += "lpCertifyMaxRows" to "${stats.lp.certifyMaxRows.max.toLong()}"
        }
    }
    val farkas = stats.lp.farkasReconstructed.sum + stats.lp.farkasExactBasis.sum +
        stats.lp.farkasRounded.sum + stats.lp.farkasNone.sum
    if (farkas > 0.0) {
        out += "lpFarkasAttempts" to "${farkas.toLong()}"
        out += "lpFarkasReconstructed" to "${stats.lp.farkasReconstructed.sum.toLong()}"
        out += "lpFarkasExactBasis" to "${stats.lp.farkasExactBasis.sum.toLong()}"
        out += "lpFarkasRounded" to "${stats.lp.farkasRounded.sum.toLong()}"
        out += "lpFarkasNone" to "${stats.lp.farkasNone.sum.toLong()}"
    }
    if (stats.lp.rationalFallbacks.sum > 0.0) {
        out += "lpRationalFallbacks" to "${stats.lp.rationalFallbacks.sum.toLong()}"
    }
    appendCertifierStats(out, "IntegerCertify", stats.lp.integerCertify)
    appendCertifierStats(out, "SafeObjectiveLowerBound", stats.lp.safeObjectiveLowerBound)
    appendCertifierStats(out, "ExactBasisFeasible", stats.lp.exactBasisFeasible)
    appendCertifierStats(out, "ExactFarkasRay", stats.lp.exactFarkasRay)
    appendCertifierStats(out, "ExactPointFeasible", stats.lp.exactPointFeasible)
    appendCertifierStats(out, "RationalOutcome", stats.lp.rationalOutcome)
    out += continuationStatPairs("lp", stats.lp.continuation)
    for ((phase, metrics) in stats.lp.phases) {
        val prefix = "lpPhase_$phase"
        out += "${prefix}_Calls" to "${metrics.calls}"
        out += "${prefix}_Nanos" to "${metrics.nanos}"
        out += "${prefix}_Work" to "${metrics.work}"
        out += "${prefix}_Pivots" to "${metrics.pivots}"
        out += "${prefix}_Steps" to "${metrics.steps}"
        for ((outcome, count) in metrics.outcomes) out += "${prefix}_$outcome" to "$count"
    }
    val basis = stats.lp.basisVerification
    if (basis.calls > 0L) {
        out += "lpRationalBasisCalls" to "${basis.calls}"
        out += "lpRationalBasisEligible" to "${basis.eligible}"
        out += "lpRationalBasisFactories" to "${basis.factoryCalls}"
        out += "lpRationalBasisBuilds" to "${basis.builds}"
        out += "lpRationalBasisReuse" to "${basis.reuse}"
        out += "lpRationalBasisSolves" to "${basis.solves}"
        out += "lpRationalBasisRestarts" to "${basis.restarts}"
        out += "lpRationalBasisChecks" to "${basis.checks}"
        out += "lpRationalBasisWork" to "${basis.work.values.sum()}"
        out += "lpRationalBasisAllocation" to "${basis.allocation.values.sum()}"
        for ((phase, work) in basis.work) out += "lpRationalBasisWork_$phase" to "$work"
        for ((phase, bytes) in basis.allocation) out += "lpRationalBasisAllocation_$phase" to "$bytes"
        for ((reason, count) in basis.declines) out += "lpRationalBasisDecline_$reason" to "$count"
        for ((terminal, count) in basis.terminalDeclines) out += "lpRationalBasisTerminal_$terminal" to "$count"
        for ((route, count) in basis.routes) out += "lpRationalBasisRoute_$route" to "$count"
    }
    if (stats.lp.warmStartAttempts.sum > 0.0) {
        appendWarmStartStats(out, "", stats.lp.warmStartAttempts.sum, stats.lp.warmStartHits.sum)
    }
    if (stats.lp.exactInputAttempts.sum > 0.0) {
        out += "lpExactInputAttempts" to "${stats.lp.exactInputAttempts.sum.toLong()}"
        out += "lpExactInputRejections" to "${stats.lp.exactInputRejections.sum.toLong()}"
    }
    if (stats.lp.cutCandidates.sum > 0.0 || stats.lp.cutSelected.sum > 0.0 || stats.lp.cutActive.max.isFinite()) {
        out += "lpCutCandidates" to "${stats.lp.cutCandidates.sum.toLong()}"
        out += "lpCutSelected" to "${stats.lp.cutSelected.sum.toLong()}"
        if (stats.lp.cutActive.max.isFinite()) {
            out += "lpCutActive" to "${stats.lp.cutActive.max.toLong()}"
        }
    }
    if (stats.lp.rootReducedCostFixes.sum > 0.0) {
        out += "lpRootReducedCostFixes" to "${stats.lp.rootReducedCostFixes.sum.toLong()}"
    }
    if (stats.lp.rootMatrixMinValue.isFinite()) {
        // Full precision: rounding would report a badly scaled matrix's tiny coefficient as zero.
        out += "lpRootMatrixMin" to "${stats.lp.rootMatrixMinValue}"
        out += "lpRootMatrixMax" to "${stats.lp.rootMatrixMaxValue}"
        out += "lpRootRowRatio" to "${stats.lp.rootRowRatio}"
    }
    if (splits > 0.0) {
        out += "lpComponentSplits" to "${splits.toLong()}"
        out += "lpComponentBlocksMax" to "${stats.lp.componentBlocks.max.toLong()}"
    }
    out += "lpBackjumps" to "${stats.lp.backjumps.sum.toLong()}"
    out += "lpLagrangianPruned" to "${lagrangian.toLong()}"
    out += "lpEnergeticPruned" to "${energetic.toLong()}"
    out += "lpMs" to "${stats.lp.ms}"
    if (stats.lp.rootBound.isFinite()) out += "lpRootBound" to "${stats.lp.rootBound}"
    return out
}

private fun appendRouteCostTotals(
    out: MutableList<Pair<String, String>>,
    name: String,
    passes: Double,
    pivots: Double,
    work: Double,
) {
    if (!(passes > 0.0)) return
    out += "lp${name}Passes" to "${passes.toLong()}"
    out += "lp${name}Pivots" to "${pivots.toLong()}"
    out += "lp${name}WorkOps" to "${work.toLong()}"
}

private fun appendWarmStartStats(
    out: MutableList<Pair<String, String>>,
    name: String,
    attempts: Double,
    hits: Double,
) {
    out += "lp${name}WarmStartAttempts" to "${attempts.toLong()}"
    out += "lp${name}WarmStartHits" to "${hits.toLong()}"
    if (attempts > 0.0) out += "lp${name}WarmStartHitRate" to round4(hits / attempts)
}

private fun appendRefactorizationReasons(
    out: MutableList<Pair<String, String>>,
    name: String,
    stats: LpRouteSolveStats,
) {
    out += "lp${name}RefactorInitial" to "${stats.initialRefactorizations.sum.toLong()}"
    out += "lp${name}RefactorWarmStart" to "${stats.warmStartRefactorizations.sum.toLong()}"
    out += "lp${name}RefactorSingularRecovery" to "${stats.singularRecoveryRefactorizations.sum.toLong()}"
    out += "lp${name}RefactorUpdateLimit" to "${stats.updateLimitRefactorizations.sum.toLong()}"
    out += "lp${name}RefactorBackendRequested" to "${stats.backendRequestedRefactorizations.sum.toLong()}"
    out += "lp${name}RefactorReconcileRecovery" to "${stats.reconcileRecoveryRefactorizations.sum.toLong()}"
    out += "lp${name}RefactorNumericalRecovery" to "${stats.numericalRecoveryRefactorizations.sum.toLong()}"
    out += "lp${name}RefactorPrimal" to "${stats.primalRefactorizations.sum.toLong()}"
}

private fun appendRouteSolveStats(out: MutableList<Pair<String, String>>, name: String, stats: LpRouteSolveStats) {
    if (stats.passes.sum == 0.0) return
    appendWarmStartStats(out, name, stats.warmStartAttempts.sum, stats.warmStartHits.sum)
    val refactorizations = stats.initialRefactorizations.sum + stats.warmStartRefactorizations.sum +
        stats.singularRecoveryRefactorizations.sum + stats.updateLimitRefactorizations.sum +
        stats.backendRequestedRefactorizations.sum + stats.reconcileRecoveryRefactorizations.sum +
        stats.numericalRecoveryRefactorizations.sum + stats.primalRefactorizations.sum
    out += "lp${name}Refactorizations" to "${refactorizations.toLong()}"
    appendRefactorizationReasons(out, name, stats)
    out += "lp${name}SingularRefactorizations" to "${stats.singularRefactorizations.sum.toLong()}"
    out += "lp${name}SmallPivotBails" to "${stats.smallPivotBails.sum.toLong()}"
}

private fun appendCertifierStats(out: MutableList<Pair<String, String>>, name: String, stats: LpCertifierStats) {
    out += "lp${name}Attempts" to "${stats.attempts.sum.toLong()}"
    out += "lp${name}Successes" to "${stats.successes.sum.toLong()}"
    out += "lp${name}Declines" to "${stats.declines.sum.toLong()}"
    if (stats.attempts.sum > 0.0) out += "lp${name}SuccessRate" to round4(stats.successes.sum / stats.attempts.sum)
    appendRouteCertifierStats(out, name, "Node", stats.node)
    appendRouteCertifierStats(out, name, "Standalone", stats.standalone)
    appendRouteCertifierStats(out, name, "Component", stats.component)
    appendRouteCertifierStats(out, name, "Root", stats.root)
}

private fun appendRouteCertifierStats(
    out: MutableList<Pair<String, String>>,
    certifier: String,
    route: String,
    stats: LpCertifierRouteStats,
) {
    out += "lp${certifier}${route}Attempts" to "${stats.attempts.sum.toLong()}"
    out += "lp${certifier}${route}Successes" to "${stats.successes.sum.toLong()}"
    out += "lp${certifier}${route}Declines" to "${stats.declines.sum.toLong()}"
    if (stats.attempts.sum > 0.0) {
        out += "lp${certifier}${route}SuccessRate" to round4(stats.successes.sum / stats.attempts.sum)
    }
}
