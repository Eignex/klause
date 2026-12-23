package com.eignex.klause.bnb

import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// Modular branch-and-bound engine.
//
// Owns:
// - open-node tree (`BnbTree`) with persistent global dual bound across restarts and incumbents;
// - warm-started node LP solves at every processed node;
// - root cut separation via `BnbNodeAdapter.separateRootCuts` (`lp/cut`);
// - reliability pseudocost branching with LP-iteration-budgeted strong-branching probes (`ReliabilityBrancher`);
// - pluggable node domain propagation and feasibility checking (`BnbNodeAdapter`), supporting Boolean,
//   integer, and real column `[l, u]` box updates and local linear rows.
internal class BnbEngine(
    private val adapter: BnbNodeAdapter,
    private val config: BnbConfig = BnbConfig(),
    val pseudocosts: PseudocostStore = PseudocostStore(config.reliabilityThreshold),
    private val clock: TimeSource.WithComparableMarks = TimeSource.Monotonic,
) {
    val tree = BnbTree(config.dfsTieBreak)
    val stats = BnbStats()
    private val brancher = ReliabilityBrancher(pseudocosts, config)

    private var rootInitialized = false
    private var plungeNode: BnbNode? = null
    private var plungeDepth = 0
    private var nodesSinceRestart = 0L
    private var activeNodeDualBound: Double = Double.POSITIVE_INFINITY
    private var activeNodeExactDualBound: BigFraction? = null

    private var appliedGapPrune: Boolean = false
    private var gapFloor: Double = Double.POSITIVE_INFINITY
    private var gapExactFloor: BigFraction? = null
    private var prunedByExternalCutoff: Boolean = false
    private var minExternalCutoffApplied: Double = Double.POSITIVE_INFINITY
    private var lastPrunedCutoff: Double = Double.POSITIVE_INFINITY
    private var lastPrunedExactCutoff: BigFraction? = null
    private var unresolvedBound: Double = Double.POSITIVE_INFINITY
    private var unresolvedExactBound: BigFraction? = null
    private var unresolvedReason: TerminationReason = TerminationReason.RepresentationDeclined

    var incumbentObjective: Double = Double.POSITIVE_INFINITY
        private set
    var exactIncumbentObjective: BigFraction? = null
        private set
    var incumbentWitness: Any? = null
        private set

    var terminal: BnbTerminal? = null
        private set

    val isDone: Boolean get() = terminal != null
    val globalDualBound: Double get() = tree.globalDualBound
    val globalExactDualBound: BigFraction? get() = tree.globalExactDualBound

    // Stops the current plunge, returns any pending plunge child to the open-node heap without
    // discarding any open node, and preserves the persistent global dual bound.
    fun restart() {
        plungeNode?.let {
            tree.push(it)
            plungeNode = null
        }
        plungeDepth = 0
        nodesSinceRestart = 0L
        stats.restarts++
        refreshDualBound()
    }

    // Record an external or local incumbent improvement and prune dominated open nodes.
    fun acceptIncumbent(objective: Double, exactObjective: BigFraction?, witness: Any): Boolean {
        val better = when {
            !incumbentObjective.isFinite() -> true
            exactObjective != null && exactIncumbentObjective != null -> exactObjective <
                checkNotNull(exactIncumbentObjective)
            else -> objective < incumbentObjective - config.boundPruningTolerance
        }
        if (!better) return false
        incumbentObjective = objective
        exactIncumbentObjective = exactObjective
        incumbentWitness = witness
        stats.incumbentsFound++
        adapter.onIncumbentFound(objective, exactObjective, witness)
        val info = effectiveCutoffInfo()
        val pruned = pruneOpenTree(info)
        if (pruned > 0) refreshDualBound()
        return true
    }

    // Run until completion or `stop`.
    fun run(stop: ExecutionControl): BnbTerminal {
        while (true) {
            runSlice(stop, Long.MAX_VALUE, -1L)?.let { return it }
        }
    }

    // Advance up to `sliceNodes` processed nodes or `sliceMillis` ms (whichever comes first),
    // pausing cleanly while preserving the open-node tree, dual bound, and pseudocost store.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    fun runSlice(
        stop: ExecutionControl,
        sliceMillis: Long = Long.MAX_VALUE,
        sliceNodes: Long = -1L,
        workExpired: (() -> Boolean)? = null,
    ): BnbTerminal? {
        terminal?.let { return it }
        val sliceDeadline = if (sliceMillis == Long.MAX_VALUE) null else clock.markNow() + sliceMillis.milliseconds
        val sliceStop = if (sliceDeadline == null || !config.preemptOnSliceDeadline) {
            stop
        } else {
            stop.includingStop(ExecutionControl.until(sliceDeadline))
        }
        var sliceProcessed = 0L

        if (!rootInitialized) {
            rootInitialized = true
            val root = BnbNode(
                id = tree.allocateId(),
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY,
                estimate = Double.NEGATIVE_INFINITY,
                adapterState = null,
            )
            tree.push(root)
            stats.peakOpenNodes = maxOf(stats.peakOpenNodes, tree.openCount.toLong())
        }

        while (true) {
            if (stop()) {
                return finishStopped(TerminationReason.Cancelled)
            }
            if (sliceProcessed > 0L) {
                if (sliceNodes >= 0L && sliceProcessed >= sliceNodes) return null
                if (workExpired?.invoke() == true) return null
                if (sliceDeadline != null && sliceDeadline.hasPassedNow()) return null
            }

            if (config.restartNodeInterval > 0L && nodesSinceRestart >= config.restartNodeInterval) {
                restart()
            }

            val cutoffBeforePop = effectiveCutoffInfo()
            if (shouldPruneOpenTree(cutoffBeforePop)) {
                pruneOpenTree(cutoffBeforePop)
            }

            val node = nextNode()
            if (node == null) {
                return finishExhausted()
            }

            val cutoffInfo = effectiveCutoffInfo()
            if (isBoundPruned(
                    node.dualBound,
                    node.exactDualBound,
                    cutoffInfo.cutoff,
                    cutoffInfo.exactCutoff,
                    config.boundPruningTolerance,
                )
            ) {
                recordPrune(cutoffInfo, node.dualBound, node.exactDualBound, viaGapOnly = false)
                stats.prunedByCutoffBeforeSolve++
                adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
                refreshDualBound()
                if (checkGapClosed()) return requireNotNull(terminal)
                continue
            }

            // Refresh global dual bound with this node active.
            activeNodeDualBound = node.dualBound
            activeNodeExactDualBound = node.exactDualBound
            refreshDualBound()
            if (checkGapClosed()) {
                activeNodeDualBound = Double.POSITIVE_INFINITY
                activeNodeExactDualBound = null
                tree.push(node)
                return requireNotNull(terminal)
            }

            stats.nodesProcessed++
            sliceProcessed++
            nodesSinceRestart++
            if (node.depth > stats.maxDepth) stats.maxDepth = node.depth

            val outcome = try {
                processNode(node, stop, sliceStop)
            } finally {
                activeNodeDualBound = Double.POSITIVE_INFINITY
                activeNodeExactDualBound = null
            }
            when (outcome) {
                NodeOutcome.Continue -> Unit
                NodeOutcome.PauseSlice -> {
                    stats.nodesProcessed--
                    sliceProcessed--
                    nodesSinceRestart--
                    return null
                }
                is NodeOutcome.Done -> return outcome.terminal
            }
            refreshDualBound()
            if (checkGapClosed()) return requireNotNull(terminal)
        }
    }

    private sealed interface NodeOutcome {
        data object Continue : NodeOutcome
        data object PauseSlice : NodeOutcome
        data class Done(val terminal: BnbTerminal) : NodeOutcome
    }

    private fun nextNode(): BnbNode? {
        val plunge = plungeNode
        if (plunge != null) {
            plungeNode = null
            return plunge
        }
        plungeDepth = 0
        return tree.popBestBound()
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun processNode(
        node: BnbNode,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
    ): NodeOutcome {
        // 1. Synchronize domain propagator + LP state and run pluggable propagation.
        when (val prop = adapter.syncToNode(node, sliceStop)) {
            is BnbPropagationOutcome.Infeasible -> {
                stats.prunedByPropagation++
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = prop.evidence)
                return NodeOutcome.Continue
            }
            BnbPropagationOutcome.Paused -> {
                tree.push(node)
                return NodeOutcome.PauseSlice
            }
            is BnbPropagationOutcome.Indeterminate -> {
                if (sliceStop() && !stop()) {
                    tree.push(node)
                    return NodeOutcome.PauseSlice
                }
                stats.unresolvedLeaves++
                return NodeOutcome.Done(finishStopped(prop.reason))
            }
            is BnbPropagationOutcome.Consistent -> Unit
        }

        // Allow adapter pre-LP branching (e.g. unassigned Booleans outside LP on open theories).
        adapter.preLpBranch(node, sliceStop)?.let { branch ->
            if (branch.children.isEmpty()) {
                if (sliceStop() && !stop()) {
                    tree.push(node)
                    return NodeOutcome.PauseSlice
                }
                stats.unresolvedLeaves++
                return NodeOutcome.Done(finishStopped(TerminationReason.BudgetExhausted))
            }
            stats.adapterDecisions++
            enqueueBranch(
                node,
                branch,
                node.dualBound,
                node.exactDualBound,
                node.warmBasis,
                node.parentLpObjective,
                node.dualBoundCap,
            )
            return NodeOutcome.Continue
        }

        // 2. Solve node LP warm-started from parent basis (1 LP solve per processed node).
        var lpResult = adapter.solveNodeLp(node, node.warmBasis, sliceStop)
        stats.nodeLpSolves++
        when (lpResult) {
            is BnbNodeLpResult.Optimal -> stats.totalLpIterations += lpResult.iterations
            is BnbNodeLpResult.Infeasible -> stats.totalLpIterations += lpResult.iterations
            is BnbNodeLpResult.Unbounded -> stats.totalLpIterations += lpResult.iterations
            is BnbNodeLpResult.Indeterminate -> stats.totalLpIterations += lpResult.iterations
        }

        // 3. Root cut separation through lp/cut under default config.
        if (node.depth == 0 && config.rootCutRounds && lpResult is BnbNodeLpResult.Optimal &&
            !lpResult.isFallback && !sliceStop()
        ) {
            val tightened = adapter.separateRootCuts(node, lpResult, sliceStop)
            if (tightened !== lpResult) {
                lpResult = tightened
                when (tightened) {
                    is BnbNodeLpResult.Optimal -> stats.totalLpIterations += tightened.iterations
                    is BnbNodeLpResult.Infeasible -> stats.totalLpIterations += tightened.iterations
                    is BnbNodeLpResult.Unbounded -> stats.totalLpIterations += tightened.iterations
                    is BnbNodeLpResult.Indeterminate -> stats.totalLpIterations += tightened.iterations
                }
            }
        }

        when (lpResult) {
            is BnbNodeLpResult.Infeasible -> {
                stats.prunedByInfeasibility++
                // Observe large gain for pseudocost update when a branch makes the child infeasible.
                if (node.branchColumn >= 0 && node.parentLpObjective.isFinite()) {
                    val infGain = maxOf(pseudocosts.globalAvgDown(), pseudocosts.globalAvgUp()) * 2.0
                    pseudocosts.observe(node.branchColumn, node.branchUpper, infGain, node.branchFraction)
                }
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = lpResult.evidence)
                return NodeOutcome.Continue
            }

            is BnbNodeLpResult.Unbounded -> {
                val confirmed = adapter.checkUnbounded(node, lpResult, sliceStop)
                if (confirmed != null) {
                    return NodeOutcome.Done(BnbTerminal.Unbounded(confirmed).also { terminal = it })
                }
                adapter.unboundedIncumbent(node, lpResult, sliceStop)?.let {
                    acceptIncumbent(it.objective, it.exactObjective, it.witness)
                }
                val relaxationBranch = adapter.onUnboundedRelaxation(node, lpResult, sliceStop)
                if (relaxationBranch != null && relaxationBranch.children.isNotEmpty()) {
                    stats.adapterDecisions++
                    enqueueBranch(
                        node,
                        relaxationBranch,
                        node.dualBound,
                        node.exactDualBound,
                        null,
                        node.parentLpObjective,
                        node.dualBoundCap,
                    )
                    return NodeOutcome.Continue
                }
                if (sliceStop() && !stop()) {
                    tree.push(node)
                    return NodeOutcome.PauseSlice
                }
                recordUnresolvedLeaf(node.dualBound, node.exactDualBound, TerminationReason.Unsupported)
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                return NodeOutcome.Continue
            }

            is BnbNodeLpResult.Indeterminate -> {
                if (lpResult.paused || (sliceStop() && !stop())) {
                    tree.push(node)
                    return NodeOutcome.PauseSlice
                }
                stats.unresolvedLeaves++
                return NodeOutcome.Done(finishStopped(lpResult.reason))
            }

            is BnbNodeLpResult.Optimal -> {
                // 4. Update pseudocost store from parent -> child LP objective gain.
                if (!lpResult.isFallback && node.branchColumn >= 0 &&
                    node.parentLpObjective.isFinite() && lpResult.objective.isFinite()
                ) {
                    val delta = lpResult.objective - node.parentLpObjective
                    pseudocosts.observe(node.branchColumn, node.branchUpper, delta, node.branchFraction)
                }

                val rawBound = maxOf(
                    node.dualBound,
                    effectiveDualBound(
                        lpResult.certifiedBound,
                        adapter.integralObjective,
                        config.boundPruningTolerance,
                    ),
                )
                val cappedByRc = node.dualBoundCap.isFinite() && rawBound > node.dualBoundCap
                val nodeBound = if (cappedByRc) node.dualBoundCap else rawBound
                val nodeExactBound = if (cappedByRc) {
                    null
                } else {
                    strongerExactBound(node.exactDualBound, lpResult.exactBound)
                }
                activeNodeDualBound = nodeBound
                activeNodeExactDualBound = nodeExactBound
                refreshDualBound()

                // 5. Bound pruning against standing incumbent / external cutoff.
                val cutoffInfo = effectiveCutoffInfo()
                val boundPruned = isBoundPruned(
                    nodeBound,
                    nodeExactBound,
                    cutoffInfo.cutoff,
                    cutoffInfo.exactCutoff,
                    config.boundPruningTolerance,
                )
                val gapPruned = !boundPruned && (cutoffInfo.cutoff.isFinite() || cutoffInfo.exactCutoff != null) &&
                    adapter.closesGap(cutoffInfo.cutoff, cutoffInfo.exactCutoff, nodeBound, nodeExactBound)
                if (boundPruned || gapPruned) {
                    recordPrune(cutoffInfo, nodeBound, nodeExactBound, viaGapOnly = gapPruned)
                    stats.prunedByBound++
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                    return NodeOutcome.Continue
                }
                if (checkGapClosed()) {
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                    return NodeOutcome.Done(requireNotNull(terminal))
                }

                // 6. Reduced-cost fixing / domain tightening.
                var nodeDualBoundCap = node.dualBoundCap
                if (!lpResult.isFallback && cutoffInfo.cutoff.isFinite()) {
                    when (val fix = adapter.applyReducedCostFixing(node, lpResult, cutoffInfo.cutoff, sliceStop)) {
                        is BnbPropagationOutcome.Infeasible -> {
                            recordPrune(cutoffInfo, nodeBound, nodeExactBound, viaGapOnly = false)
                            stats.prunedByBound++
                            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = fix.evidence)
                            return NodeOutcome.Continue
                        }
                        is BnbPropagationOutcome.Indeterminate -> {
                            if (sliceStop() && !stop()) {
                                tree.push(node)
                                return NodeOutcome.PauseSlice
                            }
                            stats.unresolvedLeaves++
                            return NodeOutcome.Done(finishStopped(fix.reason))
                        }
                        BnbPropagationOutcome.Paused -> {
                            tree.push(node)
                            return NodeOutcome.PauseSlice
                        }
                        is BnbPropagationOutcome.Consistent -> {
                            if (fix.boundChanges.isNotEmpty() && cutoffInfo.externalTighter) {
                                recordPrune(cutoffInfo, nodeBound, nodeExactBound, viaGapOnly = false)
                            }
                            if (fix.dualBoundCap.isFinite()) {
                                nodeDualBoundCap = minOf(nodeDualBoundCap, fix.dualBoundCap)
                            }
                        }
                    }
                }

                // 7. Primal check / rounding heuristic / adapter-specific branching (spatial, indicators, etc.).
                when (val check = adapter.checkPrimalPoint(node, lpResult, sliceStop)) {
                    is BnbIncumbentCheck.Feasible -> {
                        acceptIncumbent(check.objective, check.exactObjective, check.witness)
                        if (adapter.isSatisfactionComplete()) {
                            return NodeOutcome.Done(
                                BnbTerminal.Optimal(
                                    objective = check.objective,
                                    exactObjective = check.exactObjective,
                                    witness = check.witness,
                                    dualBound = check.objective,
                                    exactDualBound = check.exactObjective,
                                    gapClosed = false,
                                ).also { terminal = it },
                            )
                        }
                        val newCutoffInfo = effectiveCutoffInfo()
                        val newBoundPruned = isBoundPruned(
                            nodeBound,
                            nodeExactBound,
                            newCutoffInfo.cutoff,
                            newCutoffInfo.exactCutoff,
                            config.boundPruningTolerance,
                        )
                        val newGapPruned = !newBoundPruned &&
                            (newCutoffInfo.cutoff.isFinite() || newCutoffInfo.exactCutoff != null) &&
                            adapter.closesGap(
                                newCutoffInfo.cutoff,
                                newCutoffInfo.exactCutoff,
                                nodeBound,
                                nodeExactBound,
                            )
                        if (newBoundPruned || newGapPruned) {
                            recordPrune(newCutoffInfo, nodeBound, nodeExactBound, viaGapOnly = newGapPruned)
                            stats.prunedByBound++
                            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                            return NodeOutcome.Continue
                        }
                        if (check.canCloseLeaf) {
                            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                            return NodeOutcome.Continue
                        }
                        // Even when a primal heuristic found an incumbent from a fractional LP point,
                        // fall through to check whether LP point itself is integral or needs branching.
                        val sel = if (lpResult.isFallback) {
                            BranchSelection.None
                        } else {
                            brancher.select(node, lpResult, adapter, stats, sliceStop)
                        }
                        return applySelection(
                            node,
                            lpResult,
                            nodeBound,
                            nodeExactBound,
                            nodeDualBoundCap,
                            sel,
                            stop,
                            sliceStop,
                        )
                    }

                    BnbIncumbentCheck.Infeasible -> {
                        stats.prunedByInfeasibility++
                        adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                        return NodeOutcome.Continue
                    }

                    BnbIncumbentCheck.Paused -> {
                        tree.push(node)
                        return NodeOutcome.PauseSlice
                    }

                    is BnbIncumbentCheck.Indeterminate -> {
                        if (sliceStop() && !stop()) {
                            tree.push(node)
                            return NodeOutcome.PauseSlice
                        }
                        stats.unresolvedLeaves++
                        return NodeOutcome.Done(finishStopped(check.reason))
                    }

                    is BnbIncumbentCheck.UnresolvedLeaf -> {
                        recordUnresolvedLeaf(
                            minOf(nodeBound, check.bound),
                            check.exactBound ?: nodeExactBound,
                            check.reason,
                        )
                        adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                        return NodeOutcome.Continue
                    }

                    is BnbIncumbentCheck.NeedsBranching -> {
                        if (check.branch != null) {
                            if (check.branch.children.isEmpty()) {
                                stats.unresolvedLeaves++
                                return NodeOutcome.Done(finishStopped(TerminationReason.BudgetExhausted))
                            }
                            stats.adapterDecisions++
                            enqueueBranch(
                                node,
                                check.branch,
                                nodeBound,
                                nodeExactBound,
                                lpResult.basis,
                                lpResult.objective,
                                nodeDualBoundCap,
                            )
                            return NodeOutcome.Continue
                        }
                        val sel = if (lpResult.isFallback) {
                            BranchSelection.None
                        } else {
                            brancher.select(node, lpResult, adapter, stats, sliceStop)
                        }
                        return applySelection(
                            node,
                            lpResult,
                            nodeBound,
                            nodeExactBound,
                            nodeDualBoundCap,
                            sel,
                            stop,
                            sliceStop,
                        )
                    }
                }
            }
        }
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun applySelection(
        node: BnbNode,
        lpResult: BnbNodeLpResult.Optimal,
        nodeBound: Double,
        nodeExactBound: BigFraction?,
        nodeDualBoundCap: Double,
        selection: BranchSelection,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
    ): NodeOutcome = when (selection) {
        BranchSelection.None -> {
            val fallback = adapter.fallbackBranch(node, lpResult, sliceStop)
            if (fallback != null && fallback.children.isNotEmpty()) {
                stats.adapterDecisions++
                enqueueBranch(
                    node,
                    fallback,
                    nodeBound,
                    nodeExactBound,
                    lpResult.basis,
                    lpResult.objective,
                    nodeDualBoundCap,
                )
                NodeOutcome.Continue
            } else if (sliceStop() && !stop()) {
                tree.push(node)
                NodeOutcome.PauseSlice
            } else if (stop()) {
                stats.unresolvedLeaves++
                NodeOutcome.Done(finishStopped(TerminationReason.RepresentationDeclined))
            } else {
                recordUnresolvedLeaf(nodeBound, nodeExactBound, TerminationReason.RepresentationDeclined)
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                NodeOutcome.Continue
            }
        }

        is BranchSelection.DomainTightening -> {
            if (selection.nodeInfeasible) {
                stats.prunedByInfeasibility++
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                NodeOutcome.Continue
            } else {
                val tightened = adapter.applyDomainTightenings(node, selection.boundChanges)
                if (tightened != null) {
                    val child = BnbNode(
                        id = tree.allocateId(),
                        parent = node,
                        depth = node.depth + 1,
                        boundChanges = tightened.boundChanges,
                        localRows = tightened.localRows,
                        dualBound = nodeBound,
                        exactDualBound = nodeExactBound,
                        warmBasis = lpResult.basis,
                        branchColumn = tightened.branchColumn,
                        branchUpper = tightened.branchUpper,
                        branchFraction = tightened.branchFraction,
                        parentLpObjective = lpResult.objective,
                        estimate = if (tightened.estimatedBound.isFinite()) tightened.estimatedBound else nodeBound,
                        adapterState = tightened.adapterState,
                        dualBoundCap = minOf(nodeDualBoundCap, tightened.dualBoundCap),
                    )
                    plungeNode = child
                    NodeOutcome.Continue
                } else if (selection.fallbackSplit != null) {
                    applySplit(node, lpResult, nodeBound, nodeExactBound, nodeDualBoundCap, selection.fallbackSplit)
                } else {
                    applySelection(
                        node,
                        lpResult,
                        nodeBound,
                        nodeExactBound,
                        nodeDualBoundCap,
                        BranchSelection.None,
                        stop,
                        sliceStop,
                    )
                }
            }
        }

        is BranchSelection.Split ->
            applySplit(node, lpResult, nodeBound, nodeExactBound, nodeDualBoundCap, selection)
    }

    private fun applySplit(
        node: BnbNode,
        lpResult: BnbNodeLpResult.Optimal,
        nodeBound: Double,
        nodeExactBound: BigFraction?,
        nodeDualBoundCap: Double,
        selection: BranchSelection.Split,
    ): NodeOutcome {
        when (selection.source) {
            BnbBranchSource.PSEUDOCOST -> stats.pseudocostDecisions++
            BnbBranchSource.PROBE -> stats.probeDecisions++
            BnbBranchSource.FALLBACK -> stats.fallbackDecisions++
            BnbBranchSource.ADAPTER -> stats.adapterDecisions++
        }
        val downEst = lpResult.objective + selection.downGain
        val upEst = lpResult.objective + selection.upGain
        val preferUpper = selection.upGain < selection.downGain
        val children = adapter.createIntegerChildren(
            node = node,
            column = selection.column,
            value = selection.value,
            floorValue = selection.floorValue,
            result = lpResult,
            downEstimate = downEst,
            upEstimate = upEst,
            preferUpper = preferUpper,
        )
        if (children.isEmpty()) {
            stats.unresolvedLeaves++
            return NodeOutcome.Done(finishStopped(TerminationReason.BudgetExhausted))
        }
        val branch = BnbBranch(children, selection.source, selection.column)
        enqueueBranch(node, branch, nodeBound, nodeExactBound, lpResult.basis, lpResult.objective, nodeDualBoundCap)
        return NodeOutcome.Continue
    }

    @Suppress("LongParameterList")
    private fun enqueueBranch(
        parent: BnbNode,
        branch: BnbBranch,
        parentDualBound: Double,
        parentExactDualBound: BigFraction?,
        warmBasis: com.eignex.klause.lp.engine.Basis?,
        parentLpObjective: Double,
        parentDualBoundCap: Double,
    ) {
        val nodes = ArrayList<BnbNode>(branch.children.size)
        var preferredChild: BnbNode? = null
        for (spec in branch.children) {
            val child = BnbNode(
                id = tree.allocateId(),
                parent = parent,
                depth = parent.depth + 1,
                boundChanges = spec.boundChanges,
                localRows = spec.localRows,
                dualBound = parentDualBound,
                exactDualBound = parentExactDualBound,
                warmBasis = warmBasis,
                branchColumn = spec.branchColumn,
                branchUpper = spec.branchUpper,
                branchFraction = spec.branchFraction,
                parentLpObjective = parentLpObjective,
                estimate = if (spec.estimatedBound.isFinite()) spec.estimatedBound else parentDualBound,
                adapterState = spec.adapterState,
                dualBoundCap = minOf(parentDualBoundCap, spec.dualBoundCap),
            )
            nodes.add(child)
            if (spec.preferred && preferredChild == null) preferredChild = child
        }
        adapter.onNodeSplit(parent, branch, nodes)

        val plungeCandidate = if (plungeDepth < config.plungeLimit || tree.openCount >= config.maxOpenNodes) {
            preferredChild ?: nodes.first()
        } else null

        for (child in nodes) {
            if (child === plungeCandidate) {
                plungeNode = child
                plungeDepth++
            } else {
                tree.push(child)
            }
        }
        val liveOpen = tree.openCount.toLong() + if (plungeNode != null) 1L else 0L
        if (liveOpen > stats.peakOpenNodes) stats.peakOpenNodes = liveOpen
    }

    private data class CutoffInfo(
        val cutoff: Double,
        val exactCutoff: BigFraction?,
        val externalTighter: Boolean,
    )

    private fun effectiveCutoffInfo(): CutoffInfo {
        val external = adapter.externalIncumbentCutoff()
        val externalExact = adapter.externalIncumbentExactCutoff()
        val local = incumbentObjective
        val localExact = exactIncumbentObjective
        val externalTighter = when {
            !external.isFinite() && externalExact == null -> false
            !local.isFinite() && localExact == null -> true
            externalExact != null && localExact != null -> externalExact < localExact
            else -> external < local
        }
        return if (externalTighter) {
            CutoffInfo(external, externalExact, externalTighter = true)
        } else {
            CutoffInfo(local, localExact, externalTighter = false)
        }
    }

    private fun shouldPruneOpenTree(info: CutoffInfo): Boolean {
        if (!info.cutoff.isFinite() && info.exactCutoff == null) return false
        if (info.cutoff < lastPrunedCutoff) return true
        val ex = info.exactCutoff
        val lastEx = lastPrunedExactCutoff
        return ex != null && (lastEx == null || ex < lastEx)
    }

    private fun pruneOpenTree(info: CutoffInfo): Int {
        if (!info.cutoff.isFinite() && info.exactCutoff == null) return 0
        lastPrunedCutoff = minOf(lastPrunedCutoff, info.cutoff)
        info.exactCutoff?.let { ex ->
            val prev = lastPrunedExactCutoff
            if (prev == null || ex < prev) lastPrunedExactCutoff = ex
        }
        return tree.pruneByCutoff(info.cutoff, config.boundPruningTolerance, info.exactCutoff) { node ->
            recordPrune(info, node.dualBound, node.exactDualBound, viaGapOnly = false)
            stats.prunedByCutoffBeforeSolve++
            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
        }
    }

    private fun recordPrune(
        info: CutoffInfo,
        nodeBound: Double,
        nodeExactBound: BigFraction?,
        viaGapOnly: Boolean,
    ) {
        if (info.externalTighter) {
            prunedByExternalCutoff = true
            minExternalCutoffApplied = minOf(minExternalCutoffApplied, info.cutoff)
        }
        if (viaGapOnly) {
            appliedGapPrune = true
            gapFloor = minOf(gapFloor, nodeBound)
            gapExactFloor = if (nodeExactBound == null) {
                null
            } else {
                val prev = gapExactFloor
                if (prev == null) nodeExactBound else if (nodeExactBound < prev) nodeExactBound else prev
            }
        }
    }

    private fun recordUnresolvedLeaf(bound: Double, exactBound: BigFraction?, reason: TerminationReason) {
        stats.unresolvedLeaves++
        unresolvedReason = reason
        if (bound < unresolvedBound) {
            unresolvedBound = bound
            unresolvedExactBound = exactBound
        } else if (bound == unresolvedBound) {
            val prev = unresolvedExactBound
            unresolvedExactBound = when {
                prev == null || exactBound == null -> null
                exactBound < prev -> exactBound
                else -> prev
            }
        }
    }

    private fun refreshDualBound() {
        val plunge = plungeNode
        val activeDualBound = activeNodeDualBound
        val activeExactDualBound = activeNodeExactDualBound
        var combinedActive = if (plunge != null) minOf(activeDualBound, plunge.dualBound) else activeDualBound
        val activeIsFinite = activeDualBound.isFinite()
        var combinedExact = when {
            plunge == null -> if (activeIsFinite) activeExactDualBound else null
            !activeIsFinite -> plunge.exactDualBound
            activeExactDualBound == null || plunge.exactDualBound == null -> null
            else -> if (plunge.exactDualBound < activeExactDualBound) plunge.exactDualBound else activeExactDualBound
        }
        if (stats.unresolvedLeaves > 0L) {
            if (unresolvedBound < combinedActive) {
                combinedActive = unresolvedBound
                combinedExact = unresolvedExactBound
            } else if (unresolvedBound == combinedActive) {
                val prev = combinedExact
                val unres = unresolvedExactBound
                combinedExact = when {
                    prev == null || unres == null -> null
                    unres < prev -> unres
                    else -> prev
                }
            }
        }
        if (tree.refreshDualBound(combinedActive, combinedExact)) {
            adapter.onDualBoundImproved(tree.globalDualBound, tree.globalExactDualBound)
        }
    }

    private fun checkGapClosed(): Boolean {
        val witness = incumbentWitness ?: return false
        if (!incumbentObjective.isFinite()) return false
        if (adapter.externalIncumbentCutoff() < incumbentObjective) return false
        if (prunedByExternalCutoff && minExternalCutoffApplied < incumbentObjective) return false
        val bound = tree.globalDualBound
        if (!bound.isFinite()) return false
        val exactBound = tree.globalExactDualBound
        val boundClosed = isBoundPruned(
            bound,
            exactBound,
            incumbentObjective,
            exactIncumbentObjective,
            config.boundPruningTolerance,
        )
        val gapClosedNow = !boundClosed &&
            adapter.closesGap(incumbentObjective, exactIncumbentObjective, bound, exactBound)
        if (!boundClosed && !gapClosedNow) return false
        val isGapClosed = appliedGapPrune || gapClosedNow
        val effBound = if (appliedGapPrune) minOf(bound, gapFloor) else bound
        val effExact = if (appliedGapPrune) {
            if (effBound < bound) gapExactFloor else exactBound
        } else {
            exactBound
        }
        terminal = BnbTerminal.Optimal(
            objective = incumbentObjective,
            exactObjective = exactIncumbentObjective,
            witness = witness,
            dualBound = effBound,
            exactDualBound = effExact,
            gapClosed = isGapClosed,
        )
        return true
    }

    private fun finishExhausted(): BnbTerminal {
        val witness = incumbentWitness
        val externalDominates = prunedByExternalCutoff && (
            !incumbentObjective.isFinite() || minExternalCutoffApplied < incumbentObjective
            )
        val unresolvedClosedByIncumbent = stats.unresolvedLeaves > 0L && witness != null &&
            incumbentObjective.isFinite() && unresolvedBound.isFinite() && !externalDominates && (
                isBoundPruned(
                    unresolvedBound,
                    unresolvedExactBound,
                    incumbentObjective,
                    exactIncumbentObjective,
                    config.boundPruningTolerance,
                ) ||
                    adapter.closesGap(
                        incumbentObjective,
                        exactIncumbentObjective,
                        unresolvedBound,
                        unresolvedExactBound,
                    )
                )
        val result = when {
            stats.unresolvedLeaves > 0L && !unresolvedClosedByIncumbent -> BnbTerminal.Stopped(
                reason = unresolvedReason,
                incumbentObjective = incumbentObjective.takeIf { it.isFinite() },
                exactIncumbentObjective = exactIncumbentObjective,
                incumbentWitness = witness,
                dualBound = minOf(tree.globalDualBound, unresolvedBound),
                exactDualBound = if (unresolvedBound < tree.globalDualBound) {
                    unresolvedExactBound
                } else {
                    tree.globalExactDualBound
                },
            )
            stats.unresolvedLeaves > 0L && unresolvedClosedByIncumbent -> {
                val bestWitness = requireNotNull(witness)
                val effDual = minOf(
                    unresolvedBound,
                    if (appliedGapPrune) gapFloor else incumbentObjective,
                    incumbentObjective,
                )
                val viaGap = appliedGapPrune || !isBoundPruned(
                    unresolvedBound,
                    unresolvedExactBound,
                    incumbentObjective,
                    exactIncumbentObjective,
                    config.boundPruningTolerance,
                )
                BnbTerminal.Optimal(
                    objective = incumbentObjective,
                    exactObjective = exactIncumbentObjective,
                    witness = bestWitness,
                    dualBound = effDual,
                    exactDualBound = if (effDual <
                        incumbentObjective) unresolvedExactBound else exactIncumbentObjective,
                    gapClosed = viaGap,
                )
            }
            externalDominates -> BnbTerminal.ExhaustedByCutoff(
                cutoff = minExternalCutoffApplied,
                dualBound = if (appliedGapPrune) {
                    minOf(gapFloor, minExternalCutoffApplied)
                } else {
                    minExternalCutoffApplied
                },
                exactDualBound = if (appliedGapPrune) gapExactFloor else null,
                gapClosed = appliedGapPrune,
                incumbentObjective = incumbentObjective.takeIf { it.isFinite() },
                exactIncumbentObjective = exactIncumbentObjective,
                incumbentWitness = witness,
            )
            witness != null && incumbentObjective.isFinite() -> if (appliedGapPrune) {
                val effDual = minOf(gapFloor, incumbentObjective)
                BnbTerminal.Optimal(
                    objective = incumbentObjective,
                    exactObjective = exactIncumbentObjective,
                    witness = witness,
                    dualBound = effDual,
                    exactDualBound = if (effDual < incumbentObjective) gapExactFloor else exactIncumbentObjective,
                    gapClosed = true,
                )
            } else {
                BnbTerminal.Optimal(
                    objective = incumbentObjective,
                    exactObjective = exactIncumbentObjective,
                    witness = witness,
                    dualBound = if (tree.globalDualBound.isFinite()) {
                        minOf(tree.globalDualBound, incumbentObjective)
                    } else {
                        incumbentObjective
                    },
                    exactDualBound = exactIncumbentObjective ?: tree.globalExactDualBound,
                    gapClosed = false,
                )
            }
            else -> BnbTerminal.Infeasible
        }
        terminal = result
        return result
    }

    private fun finishStopped(reason: TerminationReason): BnbTerminal {
        val result = BnbTerminal.Stopped(
            reason = reason,
            incumbentObjective = incumbentObjective.takeIf { it.isFinite() },
            exactIncumbentObjective = exactIncumbentObjective,
            incumbentWitness = incumbentWitness,
            dualBound = tree.globalDualBound,
            exactDualBound = tree.globalExactDualBound,
        )
        terminal = result
        return result
    }

    private fun strongerExactBound(a: BigFraction?, b: BigFraction?): BigFraction? = when {
        a == null -> b
        b == null -> a
        else -> if (b > a) b else a
    }
}
