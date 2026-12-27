package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.klause.util.withStopFlag
import com.eignex.klause.util.yieldWorker
import com.eignex.util.concurrent.parallelRun
import com.eignex.util.numbers.BigFraction
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// Modular branch-and-bound engine.
//
// Owns:
// - open-node tree (`BnbTree` via `BnbSharedTree`) with persistent global dual bound across restarts,
//   incumbents, and parallel work-stealing workers;
// - warm-started node LP solves at every processed node;
// - root cut separation via `BnbNodeAdapter.separateRootCuts` (`lp/cut`);
// - full in-root restarts re-running level-0 propagation, bounded root probing, and root cut rounds;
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
    val shared: BnbSharedTree = BnbSharedTree(
        dfsTieBreak = config.dfsTieBreak,
        reliabilityThreshold = config.reliabilityThreshold,
        integralityTolerance = config.integralityTolerance,
        boundPruningTolerance = config.boundPruningTolerance,
        concurrent = false,
        pseudocosts = pseudocosts,
    ),
) : AutoCloseable {
    val tree: BnbTree get() = shared.tree
    val stats = BnbStats()
    private val brancher = ReliabilityBrancher(pseudocosts, config)
    private val workerSlot: BnbSharedTree.WorkerSlot = shared.registerWorker()

    init {
        adapter.attachPseudocosts(pseudocosts)
    }

    private var plungeDepth = 0
    private var nodesSinceRestart = 0L
    private var autoInRootRestarts = 0
    private var nextInRootRestartNodes = config.tuning.inRootRestartMinNodes
    private var closed = false

    val incumbentObjective: Double get() = shared.incumbentObjective
    val exactIncumbentObjective: BigFraction? get() = shared.exactIncumbentObjective
    val incumbentWitness: Any? get() = shared.incumbentWitness
    val terminal: BnbTerminal? get() = shared.terminal

    val isDone: Boolean get() = shared.terminal != null
    val globalDualBound: Double get() = shared.globalDualBound
    val globalExactDualBound: BigFraction? get() = shared.globalExactDualBound

    // Stops the current plunge, returns any pending plunge child to the open-node heap without
    // discarding any open node, performs a full in-root restart (root propagation, bounded probing,
    // and root cuts), and preserves the persistent global dual bound.
    fun restart(stop: ExecutionControl = ExecutionControl.Never) {
        shared.releasePlunge(workerSlot)
        plungeDepth = 0
        nodesSinceRestart = 0L
        stats.restarts++
        reprocessAtRoot(stop, fullInRoot = true)
        refreshDualBound()
    }

    private fun reprocessAtRoot(stop: ExecutionControl, fullInRoot: Boolean) {
        val outcome = if (fullInRoot) {
            adapter.onInRootRestart(stop).also {
                stats.inRootRestarts++
                stats.inRootProbeFixings += it.probeFixings
                stats.inRootCutsAdded += it.cutsAdded
            }
        } else {
            adapter.onRestart(stop)
            BnbInRootRestartOutcome()
        }
        if (adapter.isRootInfeasible()) return
        var changed = outcome.probeFixings > 0 || outcome.cutsAdded > 0
        val cutoffForPrune = if (adapter.mayDependOnExternalCutoff()) {
            shared.effectiveCutoffInfo(adapter).takeIf { it.externalTighter }
        } else null
        val pruned = shared.pruneWhere(adapter::isNodeRefutedAtRoot, cutoffForPrune) { node ->
            stats.prunedByPropagation++
            adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
        }
        if (pruned > 0) changed = true
        adapter.consumeRestartDualBound()?.let { (rawBound, exactBound) ->
            val eff = effectiveDualBound(rawBound, adapter.integralObjective, config.boundPruningTolerance)
            if (eff.isFinite() || exactBound != null) {
                if (shared.raiseOpenDualBounds(eff, exactBound, workerSlot)) changed = true
            }
        }
        if (changed) refreshDualBound()
        val cutoffInfo = shared.effectiveCutoffInfo(adapter)
        if (cutoffInfo.cutoff.isFinite() || cutoffInfo.exactCutoff != null) {
            if (pruneOpenTree(cutoffInfo) > 0) refreshDualBound()
        }
    }

    // Record an external or local incumbent improvement and prune dominated open nodes.
    fun acceptIncumbent(objective: Double, exactObjective: BigFraction?, witness: Any): Boolean =
        shared.acceptIncumbent(objective, exactObjective, witness, adapter) { node, _, _, _ ->
            stats.prunedByCutoffBeforeSolve++
            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
        }

    // Run until completion or `stop`.
    fun run(stop: ExecutionControl): BnbTerminal {
        while (true) {
            runSlice(stop, Long.MAX_VALUE, -1L)?.let { return it }
            if (shared.concurrent && !stop()) {
                yieldWorker()
            }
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
        shared.terminal?.let { return it }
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

        fun pauseSlice(): BnbTerminal? {
            if (shared.concurrent) shared.releasePlunge(workerSlot)
            return null
        }

        while (true) {
            shared.terminal?.let { return it }
            if (stop()) {
                if (shared.concurrent) shared.releasePlunge(workerSlot)
                return shared.finishStopped(TerminationReason.Cancelled)
            }
            if (sliceProcessed > 0L) {
                if (sliceNodes >= 0L && sliceProcessed >= sliceNodes) return pauseSlice()
                if (workExpired?.invoke() == true) return pauseSlice()
                if (sliceDeadline != null && sliceDeadline.hasPassedNow()) return pauseSlice()
            }

            if (shared.concurrent) {
                adapter.syncFromSharedTree(shared, workerSlot.id, sliceStop)
            }

            val triggerInterval = config.restartNodeInterval > 0L && nodesSinceRestart >= config.restartNodeInterval
            val triggerAutoInRoot = !triggerInterval &&
                config.inRootRestarts &&
                autoInRootRestarts < config.tuning.inRootRestartMaxCount &&
                nodesSinceRestart >= nextInRootRestartNodes &&
                adapter.shouldTriggerInRootRestart()
            if (triggerInterval || triggerAutoInRoot) {
                if (triggerAutoInRoot) {
                    autoInRootRestarts++
                    val growth = config.tuning.inRootRestartGrowth.toLong()
                    nextInRootRestartNodes = if (nextInRootRestartNodes > Long.MAX_VALUE / growth) {
                        Long.MAX_VALUE
                    } else {
                        nextInRootRestartNodes * growth
                    }
                }
                restart(sliceStop)
            } else if (adapter.hasPendingRootReprocess()) {
                reprocessAtRoot(sliceStop, fullInRoot = false)
            }

            if (adapter.isRootInfeasible()) {
                return shared.finishRootInfeasible(adapter)
            }
            checkGapClosed()?.let { return it }

            val cutoffBeforePop = shared.effectiveCutoffInfo(adapter)
            if (shared.shouldPruneOpenTree(cutoffBeforePop)) {
                pruneOpenTree(cutoffBeforePop)
            }

            val claimed = when (val claim = shared.claimNext(workerSlot)) {
                is BnbClaimResult.Terminated -> return claim.terminal
                BnbClaimResult.Exhausted -> return shared.finishExhausted(adapter)
                BnbClaimResult.Wait -> {
                    if (sliceProcessed > 0L || (sliceDeadline != null && sliceDeadline.hasPassedNow()) ||
                        workExpired?.invoke() == true || lpPause?.invoke() == true
                    ) {
                        return pauseSlice()
                    }
                    // Yield briefly while a sibling expands the root or current frontier node,
                    // returning to the caller if no stealable work arrives within a few yields.
                    var yielded = 0
                    val maxYields = config.tuning.parallelWaitYieldAttempts
                    while (yielded < maxYields && !stop() && shared.terminal == null &&
                        !shared.hasStealableWork() && !shared.isExhaustedIdle()
                    ) {
                        if (sliceDeadline != null && sliceDeadline.hasPassedNow()) return pauseSlice()
                        yieldWorker()
                        yielded++
                    }
                    if (shared.terminal != null) return shared.terminal
                    if (shared.hasStealableWork() || shared.isExhaustedIdle()) continue
                    return pauseSlice()
                }
                is BnbClaimResult.Node -> claim
            }

            val node = claimed.node
            if (!claimed.fromPlunge) {
                plungeDepth = 0
            }
            if (claimed.stolen) {
                stats.nodesStolen++
            } else if (node.depth == 0) {
                stats.peakOpenNodes = maxOf(stats.peakOpenNodes, 1L)
            }

            var requeueOnFailure: BnbNode? = node
            try {
                val cutoffInfo = shared.effectiveCutoffInfo(adapter)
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
                    shared.recordPrune(cutoffInfo, node.dualBound, node.exactDualBound, viaGapOnly = gapPruned)
                    stats.prunedByCutoffBeforeSolve++
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
                    requeueOnFailure = null
                    shared.releaseActive(workerSlot, null)
                    refreshDualBound()
                    checkGapClosed()?.let { return it }
                    continue
                }

                shared.updateActiveBound(workerSlot, node.dualBound, node.exactDualBound)
                refreshDualBound()
                checkGapClosed()?.let { done ->
                    requeueOnFailure = null
                    return done
                }

                stats.nodesProcessed++
                sliceProcessed++
                nodesSinceRestart++
                if (node.depth > stats.maxDepth) stats.maxDepth = node.depth

                val outcome = processNode(node, stop, sliceStop, shouldPauseLp)
                requeueOnFailure = null
                when (outcome) {
                    NodeOutcome.Continue -> Unit
                    NodeOutcome.PauseSlice -> {
                        stats.nodesProcessed--
                        sliceProcessed--
                        nodesSinceRestart--
                        return pauseSlice()
                    }
                    is NodeOutcome.Done -> return outcome.terminal
                }
            } finally {
                shared.releaseActive(workerSlot, requeueOnFailure)
            }
            refreshDualBound()
            checkGapClosed()?.let { return it }
        }
    }

    private sealed interface NodeOutcome {
        data object Continue : NodeOutcome
        data object PauseSlice : NodeOutcome
        data class Done(val terminal: BnbTerminal) : NodeOutcome
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun processNode(
        node: BnbNode,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
        shouldPauseLp: (() -> Boolean)?,
    ): NodeOutcome {
        // 1. Synchronize domain propagator + LP state and run pluggable propagation.
        var syncDualBoundCap = node.dualBoundCap
        when (val prop = adapter.syncToNode(node, sliceStop)) {
            is BnbPropagationOutcome.Infeasible -> {
                noteCutoffDependency()
                stats.prunedByPropagation++
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = prop.evidence)
                return NodeOutcome.Continue
            }
            BnbPropagationOutcome.Paused -> return pauseNode(node)
            is BnbPropagationOutcome.Indeterminate -> return interruptNode(node, prop.reason, stop, sliceStop)
            is BnbPropagationOutcome.Consistent -> {
                if (prop.dualBoundCap.isFinite()) {
                    syncDualBoundCap = minOf(syncDualBoundCap, prop.dualBoundCap)
                }
            }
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
            if (node.depth > 0) stats.nonRootLpSolves++
        }
        stats.totalLpIterations += lpResult.iterations
        if (node.depth > 0) stats.nonRootLpIterations += lpResult.iterations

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
                noteCutoffDependency()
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
                    return NodeOutcome.Done(shared.finishDirect(BnbTerminal.Unbounded(confirmed)))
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
                return NodeOutcome.Done(shared.finishStopped(lpResult.reason))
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
                val cappedByRc = syncDualBoundCap.isFinite() && rawBound > syncDualBoundCap
                var nodeBound = if (cappedByRc) syncDualBoundCap else rawBound
                var nodeExactBound = if (cappedByRc) {
                    null
                } else {
                    strongerExactBound(node.exactDualBound, lpResult.exactBound)
                }
                shared.updateActiveBound(workerSlot, nodeBound, nodeExactBound)
                refreshDualBound()

                // 5. Bound pruning against standing incumbent / external cutoff.
                val cutoffInfo = shared.effectiveCutoffInfo(adapter)
                if (pruneByBound(node, lpResult, nodeBound, nodeExactBound, cutoffInfo)) return NodeOutcome.Continue
                checkGapClosed()?.let { done ->
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = lpResult.exactEvidence)
                    return NodeOutcome.Done(done)
                }

                // 5b. Import peer clauses at root once the unconditional dual bound and root cuts are published.
                if (node.depth == 0) {
                    when (val imported = adapter.importRootClauses(sliceStop)) {
                        is BnbPropagationOutcome.Infeasible -> {
                            if (adapter.mayDependOnExternalCutoff() && cutoffInfo.externalTighter) {
                                shared.recordExternalPrune(cutoffInfo)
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
                var nodeDualBoundCap = syncDualBoundCap
                if (!lpResult.isFallback && cutoffInfo.cutoff.isFinite()) {
                    when (val fix = adapter.applyReducedCostFixing(node, lpResult, cutoffInfo.cutoff, sliceStop)) {
                        is BnbPropagationOutcome.Infeasible -> {
                            shared.recordExternalPrune(cutoffInfo)
                            stats.prunedByBound++
                            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = fix.evidence)
                            return NodeOutcome.Continue
                        }
                        is BnbPropagationOutcome.Indeterminate ->
                            return interruptNode(node, fix.reason, stop, sliceStop)
                        BnbPropagationOutcome.Paused -> return pauseNode(node)
                        is BnbPropagationOutcome.Consistent -> {
                            if (fix.boundChanges.isNotEmpty() && cutoffInfo.externalTighter) {
                                shared.recordExternalPrune(cutoffInfo)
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
                        if (node.depth > 0) stats.nonRootLpIterations += separated.iterations
                        when (separated) {
                            is BnbNodeLpResult.Infeasible -> {
                                noteCutoffDependency()
                                stats.prunedByInfeasibility++
                                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = separated.evidence)
                                return NodeOutcome.Continue
                            }
                            is BnbNodeLpResult.Unbounded -> {
                                val confirmed = adapter.checkUnbounded(node, separated, sliceStop)
                                if (confirmed != null) {
                                    return NodeOutcome.Done(shared.finishDirect(BnbTerminal.Unbounded(confirmed)))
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
                                return NodeOutcome.Done(shared.finishStopped(separated.reason))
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
                                shared.updateActiveBound(workerSlot, nodeBound, nodeExactBound)
                                refreshDualBound()
                                if (pruneByBound(
                                        node, activeLp, nodeBound, nodeExactBound, shared.effectiveCutoffInfo(adapter),
                                    )
                                ) {
                                    return NodeOutcome.Continue
                                }
                                checkGapClosed()?.let { done ->
                                    adapter.onNodeClosed(
                                        node, prunedByBound = true, exactEvidence = activeLp.exactEvidence,
                                    )
                                    return NodeOutcome.Done(done)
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
                            shared.finishDirect(
                                BnbTerminal.Optimal(
                                    objective = check.objective,
                                    exactObjective = check.exactObjective,
                                    witness = check.witness,
                                    dualBound = check.objective,
                                    exactDualBound = check.exactObjective,
                                    gapClosed = false,
                                ),
                            ),
                        )
                    }
                    if (pruneByBound(node, activeLp, nodeBound, nodeExactBound, shared.effectiveCutoffInfo(adapter))) {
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
                        noteCutoffDependency()
                        stats.prunedByInfeasibility++
                        adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                        return NodeOutcome.Continue
                    }

                    is BnbIncumbentCheck.Unbounded ->
                        return NodeOutcome.Done(shared.finishDirect(BnbTerminal.Unbounded(check.witness)))

                    BnbIncumbentCheck.Paused -> return pauseNode(node)

                    is BnbIncumbentCheck.Indeterminate -> return interruptNode(node, check.reason, stop, sliceStop)

                    is BnbIncumbentCheck.UnresolvedLeaf -> return leaveUnresolved(
                        node, minOf(nodeBound, check.bound), check.exactBound ?: nodeExactBound, check.reason,
                    )

                    is BnbIncumbentCheck.NeedsBranching -> {
                        if (check.branch != null) {
                            if (check.branch.children.isEmpty()) {
                                stats.unresolvedLeaves++
                                return NodeOutcome.Done(shared.finishStopped(TerminationReason.BudgetExhausted))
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
        shared.pushOpen(node)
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
        return NodeOutcome.Done(shared.finishStopped(reason))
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
        info: BnbCutoffInfo,
    ): Boolean {
        val boundPruned =
            isBoundPruned(bound, exactBound, info.cutoff, info.exactCutoff, config.boundPruningTolerance)
        val gapPruned = !boundPruned && (info.cutoff.isFinite() || info.exactCutoff != null) &&
            adapter.closesGap(info.cutoff, info.exactCutoff, bound, exactBound)
        if (!boundPruned && !gapPruned) return false
        shared.recordPrune(info, bound, exactBound, viaGapOnly = gapPruned)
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
                NodeOutcome.Done(shared.finishStopped(TerminationReason.RepresentationDeclined))
            } else {
                leaveUnresolved(node, nodeBound, nodeExactBound, TerminationReason.RepresentationDeclined)
            }
        }

        is BranchSelection.DomainTightening -> {
            if (selection.nodeInfeasible) {
                noteCutoffDependency()
                stats.prunedByInfeasibility++
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
                NodeOutcome.Continue
            } else {
                val tightened = adapter.applyDomainTightenings(node, selection.boundChanges)
                if (tightened != null) {
                    val child = childNode(
                        node, tightened, nodeBound, nodeExactBound, lpResult.basis, lpResult.objective,
                        nodeDualBoundCap,
                    )
                    shared.setPlungeNode(workerSlot, child)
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
            return NodeOutcome.Done(shared.finishStopped(TerminationReason.BudgetExhausted))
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
        id = shared.allocateId(),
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
        ownerSlotId = workerSlot.id,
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

        val effectivePlungeLimit = if (!shared.incumbentObjective.isFinite()) {
            maxOf(config.plungeLimit, config.preIncumbentPlungeLimit)
        } else {
            config.plungeLimit
        }
        val plungeCandidate = if (plungeDepth < effectivePlungeLimit || shared.openCount >= config.maxOpenNodes) {
            preferredChild ?: nodes.first()
        } else null
        if (plungeCandidate != null) plungeDepth++

        val liveOpen = shared.enqueueChildren(workerSlot, nodes, plungeCandidate)
        if (liveOpen > stats.peakOpenNodes) stats.peakOpenNodes = liveOpen
    }

    private fun pruneOpenTree(info: BnbCutoffInfo): Int =
        shared.pruneOpenTree(info, adapter) { node, _, _, _ ->
            stats.prunedByCutoffBeforeSolve++
            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
        }

    private fun leaveUnresolved(
        node: BnbNode,
        bound: Double,
        exactBound: BigFraction?,
        reason: TerminationReason,
    ): NodeOutcome {
        stats.unresolvedLeaves++
        shared.recordUnresolvedLeaf(bound, exactBound, reason)
        adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
        return NodeOutcome.Continue
    }

    private fun noteCutoffDependency() {
        if (adapter.mayDependOnExternalCutoff()) {
            shared.recordExternalPrune(shared.effectiveCutoffInfo(adapter))
        }
    }

    private fun refreshDualBound() = shared.refreshDualBound(adapter)

    private fun checkGapClosed(): BnbTerminal? = shared.checkGapClosed(adapter)

    private fun strongerExactBound(a: BigFraction?, b: BigFraction?): BigFraction? = when {
        a == null -> b
        b == null -> a
        else -> if (b > a) b else a
    }

    override fun close() {
        if (closed) return
        closed = true
        shared.unregisterWorker(workerSlot)
    }

    companion object {
        // Run work-stealing parallel branch-and-bound over one shared open-node tree, pseudocost store,
        // global dual bound, incumbent, and global root bounds/cuts across `workers` threads.
        @OptIn(ExperimentalAtomicApi::class)
        fun runParallel(
            workers: Int,
            config: BnbConfig = BnbConfig(),
            stop: ExecutionControl = ExecutionControl.Never,
            clock: TimeSource.WithComparableMarks = TimeSource.Monotonic,
            createAdapter: (workerIndex: Int) -> BnbNodeAdapter,
        ): ParallelBnbResult {
            require(workers >= 1) { "workers must be >= 1" }
            if (workers == 1) {
                val adapter = createAdapter(0)
                return try {
                    BnbEngine(adapter, config, clock = clock).use { engine ->
                        val done = engine.run(stop)
                        val combined = BnbStats().apply { addFrom(engine.stats) }
                        ParallelBnbResult(
                            terminal = done,
                            stats = combined,
                            workerStats = listOf(engine.stats),
                            globalDualBound = engine.globalDualBound,
                            globalExactDualBound = engine.globalExactDualBound,
                        )
                    }
                } finally {
                    (adapter as? AutoCloseable)?.close()
                }
            }
            val finished = AtomicBoolean(false)
            val shared = BnbSharedTree(
                dfsTieBreak = config.dfsTieBreak,
                reliabilityThreshold = config.reliabilityThreshold,
                integralityTolerance = config.integralityTolerance,
                boundPruningTolerance = config.boundPruningTolerance,
                concurrent = true,
                onTerminal = { finished.store(true) },
            )
            val sharedStop = stop.withStopFlag(finished)
            val workerStats = parallelRun(List(workers) { idx ->
                {
                    val adapter = createAdapter(idx)
                    try {
                        BnbEngine(adapter, config, shared.pseudocosts, clock, shared).use { engine ->
                            try {
                                engine.run(sharedStop)
                            } finally {
                                if (shared.terminal != null) finished.store(true)
                            }
                            engine.stats
                        }
                    } finally {
                        (adapter as? AutoCloseable)?.close()
                    }
                }
            })
            val combined = BnbStats()
            for (ws in workerStats) combined.addFrom(ws)
            val terminal = shared.terminal ?: shared.finishStopped(TerminationReason.Cancelled)
            return ParallelBnbResult(
                terminal = terminal,
                stats = combined,
                workerStats = workerStats,
                globalDualBound = shared.globalDualBound,
                globalExactDualBound = shared.globalExactDualBound,
            )
        }
    }
}
