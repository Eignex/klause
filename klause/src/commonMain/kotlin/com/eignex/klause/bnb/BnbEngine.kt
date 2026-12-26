package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.result.TerminationReason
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
    val pseudocosts: PseudocostStore = PseudocostStore(
        config.reliabilityThreshold,
        config.integralityTolerance,
    ),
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
    private var boundPruneFloor: Double = Double.POSITIVE_INFINITY
    private var boundPruneExactFloor: BigFraction? = null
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
    fun restart(stop: ExecutionControl = ExecutionControl.Never) {
        plungeNode?.let {
            tree.push(it)
            plungeNode = null
        }
        plungeDepth = 0
        nodesSinceRestart = 0L
        stats.restarts++
        reprocessAtRoot(stop)
        refreshDualBound()
    }

    private fun reprocessAtRoot(stop: ExecutionControl) {
        adapter.onRestart(stop)
        if (adapter.isRootInfeasible()) return
        var changed = false
        val plunge = plungeNode
        if (plunge != null && adapter.isNodeRefutedAtRoot(plunge)) {
            plungeNode = null
            stats.prunedByPropagation++
            adapter.onNodeClosed(plunge, prunedByBound = false, exactEvidence = null)
            changed = true
        }
        val pruned = tree.pruneWhere(adapter::isNodeRefutedAtRoot) { node ->
            stats.prunedByPropagation++
            adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
        }
        if (pruned > 0) changed = true
        adapter.consumeRestartDualBound()?.let { (rawBound, exactBound) ->
            val eff = effectiveDualBound(rawBound, adapter.integralObjective, config.boundPruningTolerance)
            if (eff.isFinite() || exactBound != null) {
                if (tree.raiseOpenDualBounds(eff, exactBound)) changed = true
                val activePlunge = plungeNode
                if (activePlunge != null && activePlunge.raiseDualBound(eff, exactBound)) changed = true
            }
        }
        val cutoffInfo = effectiveCutoffInfo()
        if (cutoffInfo.cutoff.isFinite() || cutoffInfo.exactCutoff != null) {
            if (pruneOpenTree(cutoffInfo) > 0) changed = true
        }
        if (changed) refreshDualBound()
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
        lpPause: (() -> Boolean)? = null,
        workExpired: (() -> Boolean)? = null,
    ): BnbTerminal? {
        terminal?.let { return it }
        val sliceDeadline = if (sliceMillis == Long.MAX_VALUE) null else clock.markNow() + sliceMillis.milliseconds
        val sliceStop = if (sliceDeadline == null || !config.preemptOnSliceDeadline) {
            stop
        } else {
            stop.includingStop(ExecutionControl.until(sliceDeadline))
        }
        val shouldPauseLp: (() -> Boolean)? = when {
            !config.preemptOnSliceDeadline -> null
            sliceDeadline != null && lpPause != null -> {
                { sliceDeadline.hasPassedNow() || lpPause() }
            }
            sliceDeadline != null -> {
                { sliceDeadline.hasPassedNow() }
            }
            else -> lpPause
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
                restart(sliceStop)
            } else if (adapter.hasPendingRootReprocess()) {
                reprocessAtRoot(sliceStop)
            }

            if (adapter.isRootInfeasible()) {
                val cutoffInfo = effectiveCutoffInfo()
                if (cutoffInfo.externalTighter) {
                    recordExternalPrune(cutoffInfo)
                }
                plungeNode = null
                tree.clear()
                return finishExhausted()
            }
            if (checkGapClosed()) return requireNotNull(terminal)

            val cutoffBeforePop = effectiveCutoffInfo()
            if (shouldPruneOpenTree(cutoffBeforePop)) {
                pruneOpenTree(cutoffBeforePop)
            }

            val node = nextNode()
            if (node == null) {
                return finishExhausted()
            }

            val cutoffInfo = effectiveCutoffInfo()
            val boundPruned = isBoundPruned(
                node.dualBound,
                node.exactDualBound,
                cutoffInfo.cutoff,
                cutoffInfo.exactCutoff,
                config.boundPruningTolerance,
            )
            val gapPruned = !boundPruned && (cutoffInfo.cutoff.isFinite() || cutoffInfo.exactCutoff != null) &&
                adapter.closesGap(cutoffInfo.cutoff, cutoffInfo.exactCutoff, node.dualBound, node.exactDualBound)
            if (boundPruned || gapPruned) {
                recordPrune(cutoffInfo, node.dualBound, node.exactDualBound, viaGapOnly = gapPruned)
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
                processNode(node, stop, sliceStop, shouldPauseLp)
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
        shouldPauseLp: (() -> Boolean)?,
    ): NodeOutcome {
        // 1. Synchronize domain propagator + LP state and run pluggable propagation.
        when (val prop = adapter.syncToNode(node, sliceStop)) {
            is BnbPropagationOutcome.Infeasible -> {
                stats.prunedByPropagation++
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = prop.evidence)
                return NodeOutcome.Continue
            }
            BnbPropagationOutcome.Paused -> return pauseNode(node)
            is BnbPropagationOutcome.Indeterminate -> return interruptNode(node, prop.reason, stop, sliceStop)
            is BnbPropagationOutcome.Consistent -> Unit
        }

        // Allow adapter pre-LP branching (e.g. unassigned Booleans outside LP on open theories).
        adapter.preLpBranch(node, sliceStop)?.let { branch ->
            if (branch.children.isEmpty()) {
                return interruptNode(node, TerminationReason.BudgetExhausted, stop, sliceStop)
            }
            return branchUnsolved(node, branch, node.warmBasis)
        }

        // 2. Solve node LP warm-started from parent basis (1 LP solve per processed node).
        var lpResult = if (shouldPauseLp != null) {
            adapter.solveNodeLp(node, node.warmBasis, stop, shouldPauseLp)
        } else {
            adapter.solveNodeLp(node, node.warmBasis, stop)
        }
        if (lpResult !is BnbNodeLpResult.Indeterminate || !lpResult.paused) {
            stats.nodeLpSolves++
        }
        stats.totalLpIterations += lpResult.iterations

        // 3. Root cut separation through lp/cut under default config.
        if (node.depth == 0 && config.rootCutRounds && lpResult is BnbNodeLpResult.Optimal &&
            !lpResult.isFallback
        ) {
            if (sliceStop() && !stop()) {
                if (adapter.deferRootCutsForNextSlice()) return pauseNode(node)
            } else if (!stop()) {
                val tightened = adapter.separateRootCuts(node, lpResult, sliceStop)
                if (tightened !== lpResult) {
                    lpResult = tightened
                    stats.totalLpIterations += tightened.iterations
                }
            }
        }

        when (lpResult) {
            is BnbNodeLpResult.Infeasible -> {
                stats.prunedByInfeasibility++
                // Observe large gain for pseudocost update when a branch makes the child infeasible.
                if (node.branchColumn >= 0 && node.parentLpObjective.isFinite()) {
                    val avg = maxOf(pseudocosts.globalAvgDown(), pseudocosts.globalAvgUp())
                    val infGain = if (avg > 0.0) avg * 2.0 else DEFAULT_PSEUDOCOST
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
                    return branchUnsolved(node, relaxationBranch, warmBasis = null)
                }
                if (sliceStop() && !stop()) return pauseNode(node)
                return leaveUnresolved(node, node.dualBound, node.exactDualBound, TerminationReason.Unsupported)
            }

            is BnbNodeLpResult.Indeterminate -> {
                if (!stop() && (lpResult.paused || sliceStop() || shouldPauseLp?.invoke() == true)) {
                    return pauseNode(node)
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
                var nodeBound = if (cappedByRc) node.dualBoundCap else rawBound
                var nodeExactBound = if (cappedByRc) {
                    null
                } else {
                    strongerExactBound(node.exactDualBound, lpResult.exactBound)
                }
                activeNodeDualBound = nodeBound
                activeNodeExactDualBound = nodeExactBound
                refreshDualBound()

                // 5. Bound pruning against standing incumbent / external cutoff.
                val cutoffInfo = effectiveCutoffInfo()
                if (pruneByBound(node, lpResult, nodeBound, nodeExactBound, cutoffInfo)) return NodeOutcome.Continue
                if (checkGapClosed()) {
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                    return NodeOutcome.Done(requireNotNull(terminal))
                }

                // 5b. Import peer clauses at root once the unconditional dual bound and root cuts are published.
                if (node.depth == 0) {
                    when (val imported = adapter.importRootClauses(sliceStop)) {
                        is BnbPropagationOutcome.Infeasible -> {
                            if (adapter.mayDependOnExternalCutoff() && cutoffInfo.externalTighter) {
                                recordExternalPrune(cutoffInfo)
                                stats.prunedByBound++
                                adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = imported.evidence)
                            } else {
                                stats.prunedByPropagation++
                                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = imported.evidence)
                            }
                            return NodeOutcome.Continue
                        }
                        is BnbPropagationOutcome.Indeterminate ->
                            return interruptNode(node, imported.reason, stop, sliceStop)
                        BnbPropagationOutcome.Paused -> return pauseNode(node)
                        is BnbPropagationOutcome.Consistent -> Unit
                    }
                }

                // 6. Reduced-cost fixing / domain tightening.
                var nodeDualBoundCap = node.dualBoundCap
                if (!lpResult.isFallback && cutoffInfo.cutoff.isFinite()) {
                    when (val fix = adapter.applyReducedCostFixing(node, lpResult, cutoffInfo.cutoff, sliceStop)) {
                        is BnbPropagationOutcome.Infeasible -> {
                            recordExternalPrune(cutoffInfo)
                            stats.prunedByBound++
                            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = fix.evidence)
                            return NodeOutcome.Continue
                        }
                        is BnbPropagationOutcome.Indeterminate ->
                            return interruptNode(node, fix.reason, stop, sliceStop)
                        BnbPropagationOutcome.Paused -> return pauseNode(node)
                        is BnbPropagationOutcome.Consistent -> {
                            if (fix.boundChanges.isNotEmpty() && cutoffInfo.externalTighter) {
                                recordExternalPrune(cutoffInfo)
                            }
                            if (fix.dualBoundCap.isFinite()) {
                                nodeDualBoundCap = minOf(nodeDualBoundCap, fix.dualBoundCap)
                            }
                        }
                    }
                }

                // 6b. Node-local cut separation (e.g. spatial tangent cuts) with bound refresh and cutoff prune.
                var activeLp: BnbNodeLpResult.Optimal = lpResult
                if (!activeLp.isFallback && !stop()) {
                    val separated = adapter.separateNodeCuts(node, activeLp, sliceStop)
                    if (separated !== activeLp) {
                        stats.totalLpIterations += separated.iterations
                        when (separated) {
                            is BnbNodeLpResult.Infeasible -> {
                                stats.prunedByInfeasibility++
                                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = separated.evidence)
                                return NodeOutcome.Continue
                            }
                            is BnbNodeLpResult.Unbounded -> {
                                val confirmed = adapter.checkUnbounded(node, separated, sliceStop)
                                if (confirmed != null) {
                                    return NodeOutcome.Done(BnbTerminal.Unbounded(confirmed).also { terminal = it })
                                }
                                adapter.unboundedIncumbent(node, separated, sliceStop)?.let {
                                    acceptIncumbent(it.objective, it.exactObjective, it.witness)
                                }
                                val relaxationBranch = adapter.onUnboundedRelaxation(node, separated, sliceStop)
                                if (relaxationBranch != null && relaxationBranch.children.isNotEmpty()) {
                                    return branchUnsolved(node, relaxationBranch, warmBasis = null)
                                }
                                if (sliceStop() && !stop()) return pauseNode(node)
                                return leaveUnresolved(node, nodeBound, nodeExactBound, TerminationReason.Unsupported)
                            }
                            is BnbNodeLpResult.Indeterminate -> {
                                if (!stop() && (separated.paused || sliceStop() || shouldPauseLp?.invoke() == true)) {
                                    return pauseNode(node)
                                }
                                stats.unresolvedLeaves++
                                return NodeOutcome.Done(finishStopped(separated.reason))
                            }
                            is BnbNodeLpResult.Optimal -> {
                                activeLp = separated
                                val sepRawBound = maxOf(
                                    nodeBound,
                                    effectiveDualBound(
                                        activeLp.certifiedBound,
                                        adapter.integralObjective,
                                        config.boundPruningTolerance,
                                    ),
                                )
                                val sepCapped = nodeDualBoundCap.isFinite() && sepRawBound > nodeDualBoundCap
                                nodeBound = if (sepCapped) nodeDualBoundCap else sepRawBound
                                nodeExactBound = if (sepCapped) {
                                    null
                                } else {
                                    strongerExactBound(nodeExactBound, activeLp.exactBound)
                                }
                                activeNodeDualBound = nodeBound
                                activeNodeExactDualBound = nodeExactBound
                                refreshDualBound()
                                if (pruneByBound(node, activeLp, nodeBound, nodeExactBound, effectiveCutoffInfo())) {
                                    return NodeOutcome.Continue
                                }
                                if (checkGapClosed()) {
                                    adapter.onNodeClosed(
                                        node, prunedByBound = true, exactEvidence = activeLp.exactEvidence,
                                    )
                                    return NodeOutcome.Done(requireNotNull(terminal))
                                }
                            }
                        }
                    }
                }

                // 7. Primal check / rounding heuristic / adapter-specific branching (spatial, indicators, etc.).
                var check = adapter.checkPrimalPoint(node, activeLp, sliceStop)
                while (check is BnbIncumbentCheck.Feasible) {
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
                    if (pruneByBound(node, activeLp, nodeBound, nodeExactBound, effectiveCutoffInfo())) {
                        return NodeOutcome.Continue
                    }
                    if (check.canCloseLeaf) {
                        adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = activeLp.exactEvidence)
                        return NodeOutcome.Continue
                    }
                    val followUp = check.followUp ?: break
                    check = followUp
                }
                when (check) {
                    is BnbIncumbentCheck.Feasible -> Unit

                    BnbIncumbentCheck.Infeasible -> {
                        stats.prunedByInfeasibility++
                        adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                        return NodeOutcome.Continue
                    }

                    is BnbIncumbentCheck.Unbounded ->
                        return NodeOutcome.Done(BnbTerminal.Unbounded(check.witness).also { terminal = it })

                    BnbIncumbentCheck.Paused -> return pauseNode(node)

                    is BnbIncumbentCheck.Indeterminate -> return interruptNode(node, check.reason, stop, sliceStop)

                    is BnbIncumbentCheck.UnresolvedLeaf -> return leaveUnresolved(
                        node, minOf(nodeBound, check.bound), check.exactBound ?: nodeExactBound, check.reason,
                    )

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
                                activeLp.basis,
                                activeLp.objective,
                                nodeDualBoundCap,
                            )
                            return NodeOutcome.Continue
                        }
                    }
                }
                val selection = if (activeLp.isFallback) {
                    BranchSelection.None
                } else {
                    brancher.select(node, activeLp, adapter, stats, sliceStop)
                }
                return applySelection(
                    node, activeLp, nodeBound, nodeExactBound, nodeDualBoundCap, selection, stop, sliceStop,
                )
            }
        }
    }

    private fun pauseNode(node: BnbNode): NodeOutcome {
        tree.push(node)
        return NodeOutcome.PauseSlice
    }

    // The node waits for the next slice when only this one ran out, and ends the search otherwise.
    private fun interruptNode(
        node: BnbNode,
        reason: TerminationReason,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
    ): NodeOutcome {
        if (sliceStop() && !stop()) return pauseNode(node)
        stats.unresolvedLeaves++
        return NodeOutcome.Done(finishStopped(reason))
    }

    // The children of a node without an LP optimum keep the bounds of its parent.
    private fun branchUnsolved(node: BnbNode, branch: BnbBranch, warmBasis: Basis?): NodeOutcome {
        stats.adapterDecisions++
        enqueueBranch(
            node, branch, node.dualBound, node.exactDualBound, warmBasis, node.parentLpObjective, node.dualBoundCap,
        )
        return NodeOutcome.Continue
    }

    private fun pruneByBound(
        node: BnbNode,
        lpResult: BnbNodeLpResult.Optimal,
        bound: Double,
        exactBound: BigFraction?,
        info: CutoffInfo,
    ): Boolean {
        val boundPruned =
            isBoundPruned(bound, exactBound, info.cutoff, info.exactCutoff, config.boundPruningTolerance)
        val gapPruned = !boundPruned && (info.cutoff.isFinite() || info.exactCutoff != null) &&
            adapter.closesGap(info.cutoff, info.exactCutoff, bound, exactBound)
        if (!boundPruned && !gapPruned) return false
        recordPrune(info, bound, exactBound, viaGapOnly = gapPruned)
        stats.prunedByBound++
        adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
        return true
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
                pauseNode(node)
            } else if (stop()) {
                stats.unresolvedLeaves++
                NodeOutcome.Done(finishStopped(TerminationReason.RepresentationDeclined))
            } else {
                leaveUnresolved(node, nodeBound, nodeExactBound, TerminationReason.RepresentationDeclined)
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
                    plungeNode = childNode(
                        node, tightened, nodeBound, nodeExactBound, lpResult.basis, lpResult.objective,
                        nodeDualBoundCap,
                    )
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

    private fun childNode(
        parent: BnbNode,
        spec: BnbBranchChild,
        dualBound: Double,
        exactDualBound: BigFraction?,
        warmBasis: Basis?,
        lpObjective: Double,
        dualBoundCap: Double,
    ) = BnbNode(
        id = tree.allocateId(),
        parent = parent,
        depth = parent.depth + 1,
        boundChanges = spec.boundChanges,
        localRows = spec.localRows,
        dualBound = dualBound,
        exactDualBound = exactDualBound,
        warmBasis = warmBasis,
        branchColumn = spec.branchColumn,
        branchUpper = spec.branchUpper,
        branchFraction = spec.branchFraction,
        parentLpObjective = lpObjective,
        estimate = if (spec.estimatedBound.isFinite()) spec.estimatedBound else dualBound,
        adapterState = spec.adapterState,
        dualBoundCap = minOf(dualBoundCap, spec.dualBoundCap),
    )

    @Suppress("LongParameterList")
    private fun enqueueBranch(
        parent: BnbNode,
        branch: BnbBranch,
        parentDualBound: Double,
        parentExactDualBound: BigFraction?,
        warmBasis: Basis?,
        parentLpObjective: Double,
        parentDualBoundCap: Double,
    ) {
        val nodes = ArrayList<BnbNode>(branch.children.size)
        var preferredChild: BnbNode? = null
        for (spec in branch.children) {
            val child = childNode(
                parent, spec, parentDualBound, parentExactDualBound, warmBasis, parentLpObjective, parentDualBoundCap,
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
        return tree.pruneWhere(
            predicate = { node ->
                isBoundPruned(
                    node.dualBound,
                    node.exactDualBound,
                    info.cutoff,
                    info.exactCutoff,
                    config.boundPruningTolerance,
                ) || adapter.closesGap(info.cutoff, info.exactCutoff, node.dualBound, node.exactDualBound)
            },
            onPruned = { node ->
                val exactOrBound = isBoundPruned(
                    node.dualBound,
                    node.exactDualBound,
                    info.cutoff,
                    info.exactCutoff,
                    config.boundPruningTolerance,
                )
                recordPrune(info, node.dualBound, node.exactDualBound, viaGapOnly = !exactOrBound)
                stats.prunedByCutoffBeforeSolve++
                adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
            },
        )
    }

    private fun recordExternalPrune(info: CutoffInfo) {
        if (info.externalTighter) {
            prunedByExternalCutoff = true
            minExternalCutoffApplied = minOf(minExternalCutoffApplied, info.cutoff)
        }
    }

    private fun recordPrune(
        info: CutoffInfo,
        nodeBound: Double,
        nodeExactBound: BigFraction?,
        viaGapOnly: Boolean,
    ) {
        recordExternalPrune(info)
        if (viaGapOnly) {
            appliedGapPrune = true
            if (nodeBound < gapFloor) {
                gapFloor = nodeBound
                gapExactFloor = nodeExactBound
            } else if (nodeBound == gapFloor) {
                gapExactFloor = weakerExactBound(gapExactFloor, nodeExactBound)
            }
        } else {
            val exactDominated = info.exactCutoff != null && nodeExactBound != null &&
                nodeExactBound >= info.exactCutoff
            if (!exactDominated && nodeBound.isFinite() && info.cutoff.isFinite() && nodeBound < info.cutoff) {
                if (nodeBound < boundPruneFloor) {
                    boundPruneFloor = nodeBound
                    boundPruneExactFloor = nodeExactBound
                } else if (nodeBound == boundPruneFloor) {
                    boundPruneExactFloor = weakerExactBound(boundPruneExactFloor, nodeExactBound)
                }
            }
        }
    }

    private fun leaveUnresolved(
        node: BnbNode,
        bound: Double,
        exactBound: BigFraction?,
        reason: TerminationReason,
    ): NodeOutcome {
        stats.unresolvedLeaves++
        unresolvedReason = reason
        if (bound < unresolvedBound) {
            unresolvedBound = bound
            unresolvedExactBound = exactBound
        } else if (bound == unresolvedBound) {
            unresolvedExactBound = weakerExactBound(unresolvedExactBound, exactBound)
        }
        adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
        return NodeOutcome.Continue
    }

    // The exact bound both sides support, which is none when either has none.
    private fun weakerExactBound(a: BigFraction?, b: BigFraction?): BigFraction? =
        if (a == null || b == null) null else if (b < a) b else a

    private fun refreshDualBound() {
        val plunge = plungeNode
        val activeDualBound = activeNodeDualBound
        val activeExactDualBound = activeNodeExactDualBound
        var combinedActive = if (plunge != null) minOf(activeDualBound, plunge.dualBound) else activeDualBound
        val activeIsFinite = activeDualBound.isFinite()
        var combinedExact = when {
            plunge == null -> if (activeIsFinite) activeExactDualBound else null
            !activeIsFinite -> plunge.exactDualBound
            else -> weakerExactBound(activeExactDualBound, plunge.exactDualBound)
        }
        if (stats.unresolvedLeaves > 0L) {
            if (unresolvedBound < combinedActive) {
                combinedActive = unresolvedBound
                combinedExact = unresolvedExactBound
            } else if (unresolvedBound == combinedActive) {
                combinedExact = weakerExactBound(combinedExact, unresolvedExactBound)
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
        val isGapClosed = (appliedGapPrune && gapFloor < incumbentObjective) || gapClosedNow
        val effBound = minOf(bound, gapFloor, boundPruneFloor)
        val effExact = when {
            effBound == bound && bound < gapFloor && bound < boundPruneFloor -> exactBound
            effBound == gapFloor && gapFloor <= boundPruneFloor -> gapExactFloor
            effBound == boundPruneFloor -> boundPruneExactFloor
            else -> exactBound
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

    @Suppress("CyclomaticComplexMethod", "LongMethod")
    private fun finishExhausted(): BnbTerminal {
        if (adapter.mayDependOnExternalCutoff()) {
            val cutoffInfo = effectiveCutoffInfo()
            if (cutoffInfo.externalTighter) {
                recordExternalPrune(cutoffInfo)
            }
        }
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
                val effDual = minOf(unresolvedBound, gapFloor, boundPruneFloor, incumbentObjective)
                val viaGap = (appliedGapPrune && gapFloor < incumbentObjective) || !isBoundPruned(
                    unresolvedBound,
                    unresolvedExactBound,
                    incumbentObjective,
                    exactIncumbentObjective,
                    config.boundPruningTolerance,
                )
                val effExact = when {
                    effDual >= incumbentObjective -> exactIncumbentObjective
                    effDual == unresolvedBound -> unresolvedExactBound
                    effDual == gapFloor -> gapExactFloor
                    else -> boundPruneExactFloor
                }
                BnbTerminal.Optimal(
                    objective = incumbentObjective,
                    exactObjective = exactIncumbentObjective,
                    witness = bestWitness,
                    dualBound = effDual,
                    exactDualBound = effExact,
                    gapClosed = viaGap,
                )
            }
            externalDominates -> {
                val effDual = minOf(gapFloor, boundPruneFloor, minExternalCutoffApplied)
                val usedGap = appliedGapPrune && gapFloor < minExternalCutoffApplied
                BnbTerminal.ExhaustedByCutoff(
                    cutoff = minExternalCutoffApplied,
                    dualBound = effDual,
                    exactDualBound = when {
                        effDual >= minExternalCutoffApplied -> null
                        effDual == gapFloor -> gapExactFloor
                        else -> boundPruneExactFloor
                    },
                    gapClosed = usedGap,
                    incumbentObjective = incumbentObjective.takeIf { it.isFinite() },
                    exactIncumbentObjective = exactIncumbentObjective,
                    incumbentWitness = witness,
                )
            }
            witness != null && incumbentObjective.isFinite() -> {
                val effDual = minOf(gapFloor, boundPruneFloor, incumbentObjective)
                val usedGap = appliedGapPrune && gapFloor < incumbentObjective
                val effExact = when {
                    effDual >= incumbentObjective -> exactIncumbentObjective
                    effDual == gapFloor -> gapExactFloor
                    else -> boundPruneExactFloor
                }
                BnbTerminal.Optimal(
                    objective = incumbentObjective,
                    exactObjective = exactIncumbentObjective,
                    witness = witness,
                    dualBound = effDual,
                    exactDualBound = effExact,
                    gapClosed = usedGap,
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
