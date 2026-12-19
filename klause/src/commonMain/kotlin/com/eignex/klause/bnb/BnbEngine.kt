package com.eignex.klause.bnb

import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

/**
 * Modular branch-and-bound engine.
 *
 * Owns:
 * - open-node tree ([BnbTree]) with persistent global dual bound across restarts and incumbents;
 * - warm-started node LP solves at every processed node;
 * - root cut separation via [BnbNodeAdapter.separateRootCuts] (`lp/cut`);
 * - reliability pseudocost branching with LP-iteration-budgeted strong-branching probes ([ReliabilityBrancher]);
 * - pluggable node domain propagation and feasibility checking ([BnbNodeAdapter]), supporting Boolean,
 *   integer, and real column `[l, u]` box updates and local linear rows.
 */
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

    /**
     * Trigger a restart: stops the current plunge, returns any pending plunge child to the open-node
     * heap without discarding any open node, and preserves the persistent global dual bound.
     */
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

    /** Record an external or local incumbent improvement and prune dominated open nodes. */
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
        val cutoff = effectiveCutoff()
        val pruned = tree.pruneByCutoff(cutoff, config.boundPruningTolerance) { node ->
            stats.prunedByCutoffBeforeSolve++
            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
        }
        if (pruned > 0) refreshDualBound()
        return true
    }

    /** Run until completion or [stop]. */
    fun run(stop: ExecutionControl): BnbTerminal {
        while (true) {
            runSlice(stop, Long.MAX_VALUE, -1L)?.let { return it }
        }
    }

    /**
     * Advance up to [sliceNodes] processed nodes or [sliceMillis] ms (whichever comes first),
     * pausing cleanly while preserving the open-node tree, dual bound, and pseudocost store.
     */
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    fun runSlice(
        stop: ExecutionControl,
        sliceMillis: Long = Long.MAX_VALUE,
        sliceNodes: Long = -1L,
    ): BnbTerminal? {
        terminal?.let { return it }
        val sliceDeadline = if (sliceMillis == Long.MAX_VALUE) null else clock.markNow() + sliceMillis.milliseconds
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
                if (sliceDeadline != null && sliceDeadline.hasPassedNow()) return null
            }

            if (config.restartNodeInterval > 0L && nodesSinceRestart >= config.restartNodeInterval) {
                restart()
            }

            val cutoffBeforePop = effectiveCutoff()
            if (cutoffBeforePop.isFinite()) {
                tree.pruneByCutoff(cutoffBeforePop, config.boundPruningTolerance) { node ->
                    stats.prunedByCutoffBeforeSolve++
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
                }
            }

            val node = nextNode()
            if (node == null) {
                return finishExhausted()
            }

            val cutoff = effectiveCutoff()
            if (cutoff.isFinite() && node.dualBound >= cutoff - config.boundPruningTolerance) {
                stats.prunedByCutoffBeforeSolve++
                adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
                refreshDualBound()
                if (checkGapClosed()) return requireNotNull(terminal)
                continue
            }

            // Refresh global dual bound with this node active.
            refreshDualBound(node.dualBound, node.exactDualBound)
            if (checkGapClosed()) {
                tree.push(node)
                return requireNotNull(terminal)
            }

            stats.nodesProcessed++
            sliceProcessed++
            nodesSinceRestart++
            if (node.depth > stats.maxDepth) stats.maxDepth = node.depth

            when (val outcome = processNode(node, stop)) {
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
    private fun processNode(node: BnbNode, stop: ExecutionControl): NodeOutcome {
        // 1. Synchronize domain propagator + LP state and run pluggable propagation.
        when (val prop = adapter.syncToNode(node, stop)) {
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
                stats.unresolvedLeaves++
                return NodeOutcome.Done(finishStopped(prop.reason))
            }
            is BnbPropagationOutcome.Consistent -> Unit
        }

        // Allow adapter pre-LP branching (e.g. unassigned Booleans outside LP on open theories).
        adapter.preLpBranch(node, stop)?.let { branch ->
            stats.adapterDecisions++
            enqueueBranch(node, branch, node.dualBound, node.exactDualBound, node.warmBasis, node.parentLpObjective)
            return NodeOutcome.Continue
        }

        // 2. Solve node LP warm-started from parent basis (1 LP solve per processed node).
        var lpResult = adapter.solveNodeLp(node, node.warmBasis, stop)
        stats.nodeLpSolves++
        when (lpResult) {
            is BnbNodeLpResult.Optimal -> stats.totalLpIterations += lpResult.iterations
            is BnbNodeLpResult.Infeasible -> stats.totalLpIterations += lpResult.iterations
            is BnbNodeLpResult.Unbounded -> stats.totalLpIterations += lpResult.iterations
            is BnbNodeLpResult.Indeterminate -> stats.totalLpIterations += lpResult.iterations
        }

        // 3. Root cut separation through lp/cut under default config.
        if (node.depth == 0 && config.rootCutRounds && lpResult is BnbNodeLpResult.Optimal && !stop()) {
            val tightened = adapter.separateRootCuts(node, lpResult, stop)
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
                val confirmed = adapter.checkUnbounded(node, lpResult, stop)
                if (confirmed != null) {
                    return NodeOutcome.Done(BnbTerminal.Unbounded(confirmed).also { terminal = it })
                }
                stats.unresolvedLeaves++
                return NodeOutcome.Done(finishStopped(TerminationReason.Unsupported))
            }

            is BnbNodeLpResult.Indeterminate -> {
                if (lpResult.paused) {
                    tree.push(node)
                    return NodeOutcome.PauseSlice
                }
                stats.unresolvedLeaves++
                return NodeOutcome.Done(finishStopped(lpResult.reason))
            }

            is BnbNodeLpResult.Optimal -> {
                // 4. Update pseudocost store from parent -> child LP objective gain.
                if (node.branchColumn >= 0 && node.parentLpObjective.isFinite() && lpResult.objective.isFinite()) {
                    val delta = lpResult.objective - node.parentLpObjective
                    pseudocosts.observe(node.branchColumn, node.branchUpper, delta, node.branchFraction)
                }

                val nodeBound = maxOf(
                    node.dualBound,
                    effectiveDualBound(
                        lpResult.certifiedBound,
                        adapter.integralObjective,
                        config.boundPruningTolerance,
                    ),
                )
                val nodeExactBound = strongerExactBound(node.exactDualBound, lpResult.exactBound)
                refreshDualBound(nodeBound, nodeExactBound)

                // 5. Bound pruning against standing incumbent / external cutoff.
                val cutoff = effectiveCutoff()
                if (cutoff.isFinite() && (nodeBound >= cutoff - config.boundPruningTolerance ||
                        adapter.closesGap(cutoff, exactIncumbentObjective, nodeBound, nodeExactBound))
                ) {
                    stats.prunedByBound++
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                    return NodeOutcome.Continue
                }
                if (checkGapClosed()) {
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                    return NodeOutcome.Done(requireNotNull(terminal))
                }

                // 6. Reduced-cost fixing / domain tightening.
                if (cutoff.isFinite()) {
                    when (val fix = adapter.applyReducedCostFixing(node, lpResult, cutoff, stop)) {
                        is BnbPropagationOutcome.Infeasible -> {
                            stats.prunedByBound++
                            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = fix.evidence)
                            return NodeOutcome.Continue
                        }
                        is BnbPropagationOutcome.Indeterminate -> {
                            stats.unresolvedLeaves++
                            return NodeOutcome.Done(finishStopped(fix.reason))
                        }
                        BnbPropagationOutcome.Paused -> {
                            tree.push(node)
                            return NodeOutcome.PauseSlice
                        }
                        is BnbPropagationOutcome.Consistent -> Unit
                    }
                }

                // 7. Primal check / rounding heuristic / adapter-specific branching (spatial, indicators, etc.).
                when (val check = adapter.checkPrimalPoint(node, lpResult, stop)) {
                    is BnbIncumbentCheck.Feasible -> {
                        acceptIncumbent(check.objective, check.exactObjective, check.witness)
                        val newCutoff = effectiveCutoff()
                        if (newCutoff.isFinite() && (nodeBound >= newCutoff - config.boundPruningTolerance ||
                                adapter.closesGap(newCutoff, exactIncumbentObjective, nodeBound, nodeExactBound))
                        ) {
                            stats.prunedByBound++
                            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                            return NodeOutcome.Continue
                        }
                        // Even when a primal heuristic found an incumbent from a fractional LP point,
                        // fall through to check whether LP point itself is integral or needs branching.
                        val sel = brancher.select(node, lpResult, adapter, stats, stop)
                        return applySelection(node, lpResult, nodeBound, nodeExactBound, sel)
                    }

                    BnbIncumbentCheck.Infeasible -> {
                        stats.prunedByInfeasibility++
                        adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                        return NodeOutcome.Continue
                    }

                    is BnbIncumbentCheck.Indeterminate -> {
                        stats.unresolvedLeaves++
                        return NodeOutcome.Done(finishStopped(check.reason))
                    }

                    is BnbIncumbentCheck.NeedsBranching -> {
                        if (check.branch != null) {
                            stats.adapterDecisions++
                            enqueueBranch(
                                node,
                                check.branch,
                                nodeBound,
                                nodeExactBound,
                                lpResult.basis,
                                lpResult.objective,
                            )
                            return NodeOutcome.Continue
                        }
                        val sel = brancher.select(node, lpResult, adapter, stats, stop)
                        return applySelection(node, lpResult, nodeBound, nodeExactBound, sel)
                    }
                }
            }
        }
    }

    private fun applySelection(
        node: BnbNode,
        lpResult: BnbNodeLpResult.Optimal,
        nodeBound: Double,
        nodeExactBound: BigFraction?,
        selection: BranchSelection,
    ): NodeOutcome = when (selection) {
        BranchSelection.None -> {
            // No fractional integer/Boolean columns remain and adapter requested no further split: leaf closed.
            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
            NodeOutcome.Continue
        }

        is BranchSelection.DomainTightening -> {
            if (selection.nodeInfeasible) {
                stats.prunedByInfeasibility++
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
            } else {
                // Re-enqueue tightened node as a single child inheriting warm basis.
                val child = BnbNode(
                    id = tree.allocateId(),
                    parent = node,
                    depth = node.depth + 1,
                    boundChanges = selection.boundChanges,
                    localRows = emptyList(),
                    dualBound = nodeBound,
                    exactDualBound = nodeExactBound,
                    warmBasis = lpResult.basis,
                    branchColumn = -1,
                    branchUpper = false,
                    branchFraction = Double.NaN,
                    parentLpObjective = lpResult.objective,
                    estimate = nodeBound,
                    adapterState = node.adapterState,
                )
                plungeNode = child
            }
            NodeOutcome.Continue
        }

        is BranchSelection.Split -> {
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
            val branch = BnbBranch(children, selection.source, selection.column)
            enqueueBranch(node, branch, nodeBound, nodeExactBound, lpResult.basis, lpResult.objective)
            NodeOutcome.Continue
        }
    }

    private fun enqueueBranch(
        parent: BnbNode,
        branch: BnbBranch,
        parentDualBound: Double,
        parentExactDualBound: BigFraction?,
        warmBasis: com.eignex.klause.lp.engine.Basis?,
        parentLpObjective: Double,
    ) {
        if (branch.children.isEmpty()) {
            adapter.onNodeClosed(parent, prunedByBound = false, exactEvidence = null)
            return
        }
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
            )
            nodes.add(child)
            if (spec.preferred && preferredChild == null) preferredChild = child
        }
        adapter.onNodeSplit(parent, branch, nodes)

        val plungeCandidate = if (plungeDepth < config.plungeLimit) {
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

    private fun effectiveCutoff(): Double {
        val external = adapter.externalIncumbentCutoff()
        return minOf(incumbentObjective, external)
    }

    private fun refreshDualBound(
        activeDualBound: Double = Double.POSITIVE_INFINITY,
        activeExactDualBound: BigFraction? = null,
    ) {
        val plunge = plungeNode
        val combinedActive = if (plunge != null) minOf(activeDualBound, plunge.dualBound) else activeDualBound
        val combinedExact = when {
            plunge == null -> activeExactDualBound
            activeExactDualBound == null -> plunge.exactDualBound
            plunge.exactDualBound == null -> null
            else -> if (plunge.exactDualBound < activeExactDualBound) plunge.exactDualBound else activeExactDualBound
        }
        if (tree.refreshDualBound(combinedActive, combinedExact)) {
            adapter.onDualBoundImproved(tree.globalDualBound, tree.globalExactDualBound)
        }
    }

    private fun checkGapClosed(): Boolean {
        val witness = incumbentWitness ?: return false
        if (!incumbentObjective.isFinite()) return false
        val bound = tree.globalDualBound
        if (!bound.isFinite()) return false
        val closes = bound >= incumbentObjective - config.boundPruningTolerance ||
            adapter.closesGap(incumbentObjective, exactIncumbentObjective, bound, tree.globalExactDualBound)
        if (!closes) return false
        terminal = BnbTerminal.Optimal(
            objective = incumbentObjective,
            exactObjective = exactIncumbentObjective,
            witness = witness,
            dualBound = bound,
            exactDualBound = tree.globalExactDualBound,
            gapClosed = bound < incumbentObjective - config.boundPruningTolerance,
        )
        return true
    }

    private fun finishExhausted(): BnbTerminal {
        val witness = incumbentWitness
        val result = when {
            stats.unresolvedLeaves > 0L -> BnbTerminal.Stopped(
                reason = TerminationReason.RepresentationDeclined,
                incumbentObjective = incumbentObjective.takeIf { it.isFinite() },
                exactIncumbentObjective = exactIncumbentObjective,
                incumbentWitness = witness,
                dualBound = tree.globalDualBound,
                exactDualBound = tree.globalExactDualBound,
            )
            witness != null && incumbentObjective.isFinite() -> BnbTerminal.Optimal(
                objective = incumbentObjective,
                exactObjective = exactIncumbentObjective,
                witness = witness,
                dualBound = maxOf(tree.globalDualBound, incumbentObjective),
                exactDualBound = exactIncumbentObjective ?: tree.globalExactDualBound,
                gapClosed = false,
            )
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
