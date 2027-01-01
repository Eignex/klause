package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.stats.SearchStats
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult

@InternalKlauseApi
class BnbStats {
    var nodesProcessed: Long = 0L
    var nodeLpSolves: Long = 0L
    var nonRootLpSolves: Long = 0L
    var totalLpIterations: Long = 0L
    var nonRootLpIterations: Long = 0L
    var probeLpIterations: Long = 0L
    var probeCandidatesEvaluated: Long = 0L
    var probeInfeasibleFixings: Long = 0L
    var prunedByBound: Long = 0L
    var prunedByInfeasibility: Long = 0L
    var prunedByPropagation: Long = 0L
    var prunedByCutoffBeforeSolve: Long = 0L
    var pseudocostDecisions: Long = 0L
    var probeDecisions: Long = 0L
    var fallbackDecisions: Long = 0L
    var adapterDecisions: Long = 0L
    var nodesStolen: Long = 0L
    var peakOpenNodes: Long = 0L
    var maxDepth: Int = 0
    var unresolvedLeaves: Long = 0L

    fun addFrom(other: BnbStats) {
        nodesProcessed += other.nodesProcessed
        nodeLpSolves += other.nodeLpSolves
        nonRootLpSolves += other.nonRootLpSolves
        totalLpIterations += other.totalLpIterations
        nonRootLpIterations += other.nonRootLpIterations
        probeLpIterations += other.probeLpIterations
        probeCandidatesEvaluated += other.probeCandidatesEvaluated
        probeInfeasibleFixings += other.probeInfeasibleFixings
        prunedByBound += other.prunedByBound
        prunedByInfeasibility += other.prunedByInfeasibility
        prunedByPropagation += other.prunedByPropagation
        prunedByCutoffBeforeSolve += other.prunedByCutoffBeforeSolve
        pseudocostDecisions += other.pseudocostDecisions
        probeDecisions += other.probeDecisions
        fallbackDecisions += other.fallbackDecisions
        adapterDecisions += other.adapterDecisions
        nodesStolen += other.nodesStolen
        if (other.peakOpenNodes > peakOpenNodes) peakOpenNodes = other.peakOpenNodes
        if (other.maxDepth > maxDepth) maxDepth = other.maxDepth
        unresolvedLeaves += other.unresolvedLeaves
    }

    fun telemetry(rootCutRounds: Long, rootCutsAdded: Long): Map<String, Long> = linkedMapOf(
        "bnbNodes" to nodesProcessed,
        "bnbNodeLpSolves" to nodeLpSolves,
        "bnbRootCutRounds" to rootCutRounds,
        "bnbRootCutsAdded" to rootCutsAdded,
        "bnbTotalLpIterations" to totalLpIterations,
        "bnbProbeLpIterations" to probeLpIterations,
        "bnbProbeCandidates" to probeCandidatesEvaluated,
        "bnbProbeInfeasibleFixings" to probeInfeasibleFixings,
        "bnbBranchPseudocost" to pseudocostDecisions,
        "bnbBranchProbe" to probeDecisions,
        "bnbBranchFallback" to fallbackDecisions,
        "bnbBranchAdapter" to adapterDecisions,
        "bnbPrunedBound" to prunedByBound,
        "bnbPrunedInfeasible" to prunedByInfeasibility,
        "bnbPrunedPropagation" to prunedByPropagation,
        "bnbPrunedCutoff" to prunedByCutoffBeforeSolve,
        "bnbNodesStolen" to nodesStolen,
        "bnbPeakOpenNodes" to peakOpenNodes,
    )

    fun toSearchStats(
        rootCutRounds: Long = 0L,
        rootCutsAdded: Long = 0L,
        base: SearchStats = SearchStats(),
        extraLearning: Map<String, Long> = emptyMap(),
    ): SearchStats {
        val fails = prunedByInfeasibility + prunedByPropagation
        return base.copy(
            nodes = SumResult(nodesProcessed.toDouble()),
            fails = SumResult(fails.toDouble()),
            peakDepth = MaxResult(maxDepth.toDouble()),
            learning = base.learning + telemetry(rootCutRounds, rootCutsAdded) + extraLearning,
        )
    }
}
