package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.search.SearchEngine
import com.eignex.klause.solver.search.SearchStep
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

// Explicit-frontier worker for the common search engine.
//
// Owns:
// - open-node tree (`BnbTree` via `BnbSharedTree`) with persistent global dual bound across restarts,
//   incumbents, and parallel work-stealing workers;
// - node evaluation with optional warm-started LP solves;
// - root cut separation via `BnbLpAdapter.separateRootCuts` (`lp/cut`);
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
    private val frontier = BestBoundFrontier(shared, config, stats)

    init {
        adapter.attachPseudocosts(pseudocosts)
    }

    private var nodesSinceRestart = 0L
    private var autoInRootRestarts = 0
    private var nextInRootRestartNodes = config.tuning.inRootRestartMinNodes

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
        frontier.restart()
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
                if (frontier.raiseBounds(eff, exactBound)) changed = true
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
    fun runSlice(
        stop: ExecutionControl,
        sliceMillis: Long = Long.MAX_VALUE,
        sliceNodes: Long = -1L,
        lpPause: (() -> Boolean)? = null,
        workExpired: (() -> Boolean)? = null,
    ): BnbTerminal? {
        shared.terminal?.let { return it }
        return BoundSearch(stop, sliceMillis, sliceNodes, lpPause, workExpired).drive()
    }

    private inner class BoundSearch(
        private val stop: ExecutionControl,
        sliceMillis: Long,
        private val sliceNodes: Long,
        private val lpPause: (() -> Boolean)?,
        private val workExpired: (() -> Boolean)?,
    ) : SearchEngine<BnbTerminal>() {
        private val sliceDeadline =
            if (sliceMillis == Long.MAX_VALUE) null else clock.markNow() + sliceMillis.milliseconds
        private val sliceStop = if (sliceDeadline == null || !config.preemptOnSliceDeadline) {
            stop
        } else {
            stop.includingStop(ExecutionControl.until(sliceDeadline))
        }
        private val shouldPauseLp: (() -> Boolean)? = when {
            !config.preemptOnSliceDeadline -> null
            sliceDeadline != null && lpPause != null -> {
                { sliceDeadline.hasPassedNow() || lpPause() }
            }
            sliceDeadline != null -> {
                { sliceDeadline.hasPassedNow() }
            }
            else -> lpPause
        }
        private var sliceProcessed = 0L
        private var charged = false
        private lateinit var node: BnbNode
        private val evaluated = EvaluatedPoint()
        private lateinit var check: BnbIncumbentCheck

        override fun admit(): SearchStep {
            shared.terminal?.let { return emit(it) }
            if (stop()) {
                frontier.pause()
                return emit(shared.finishStopped(TerminationReason.Cancelled))
            }
            if (sliceProcessed > 0L) {
                if (sliceNodes >= 0L && sliceProcessed >= sliceNodes) return SearchStep.Pause
                if (workExpired?.invoke() == true || sliceDeadline?.hasPassedNow() == true) return SearchStep.Pause
            }
            if (shared.concurrent) adapter.syncFromSharedTree(shared, frontier.workerId, sliceStop)
            val interval = config.restartNodeInterval
            if (interval > 0L && nodesSinceRestart >= interval) return SearchStep.Restart
            if (config.inRootRestarts && autoInRootRestarts < config.tuning.inRootRestartMaxCount &&
                nodesSinceRestart >= nextInRootRestartNodes && adapter.shouldTriggerInRootRestart()
            ) {
                autoInRootRestarts++
                val growth = config.tuning.inRootRestartGrowth.toLong()
                nextInRootRestartNodes = if (nextInRootRestartNodes > Long.MAX_VALUE / growth) {
                    Long.MAX_VALUE
                } else {
                    nextInRootRestartNodes * growth
                }
                return SearchStep.Restart
            }
            if (adapter.hasPendingRootReprocess()) reprocessAtRoot(sliceStop, fullInRoot = false)
            return SearchStep.Select
        }

        override fun restart(): SearchStep {
            this@BnbEngine.restart(sliceStop)
            return SearchStep.Select
        }

        override fun select(): SearchStep {
            if (adapter.isRootInfeasible()) return emit(shared.finishRootInfeasible(adapter))
            checkGapClosed()?.let { return emit(it) }
            val cutoff = shared.effectiveCutoffInfo(adapter)
            if (shared.shouldPruneOpenTree(cutoff)) pruneOpenTree(cutoff)
            return when (val claim = frontier.claim()) {
                is BnbClaimResult.Terminated -> emit(claim.terminal)
                BnbClaimResult.Exhausted -> SearchStep.Exhausted
                BnbClaimResult.Wait -> waitForSibling()
                is BnbClaimResult.Node -> {
                    node = claim.node
                    SearchStep.Evaluate
                }
            }
        }

        private fun waitForSibling(): SearchStep {
            if (sliceProcessed > 0L || sliceDeadline?.hasPassedNow() == true ||
                workExpired?.invoke() == true || lpPause?.invoke() == true
            ) return SearchStep.Pause
            var yielded = 0
            while (yielded < config.tuning.parallelWaitYieldAttempts && !stop() && shared.terminal == null &&
                !shared.hasStealableWork() && !shared.isExhaustedIdle()
            ) {
                if (sliceDeadline?.hasPassedNow() == true) return SearchStep.Pause
                yieldWorker()
                yielded++
            }
            shared.terminal?.let { return emit(it) }
            return if (shared.hasStealableWork() || shared.isExhaustedIdle()) SearchStep.Next else SearchStep.Pause
        }

        override fun evaluate(): SearchStep {
            val cutoff = shared.effectiveCutoffInfo(adapter)
            val dominated = isBoundPruned(
                node.dualBound, node.exactDualBound, cutoff.cutoff, cutoff.exactCutoff, config.boundPruningTolerance,
            )
            val gap = !dominated && (cutoff.cutoff.isFinite() || cutoff.exactCutoff != null) &&
                adapter.closesGap(cutoff.cutoff, cutoff.exactCutoff, node.dualBound, node.exactDualBound)
            if (dominated || gap) {
                shared.recordPrune(cutoff, node.dualBound, node.exactDualBound, viaGapOnly = gap)
                stats.prunedByCutoffBeforeSolve++
                adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = null)
                return SearchStep.Next
            }

            frontier.updateBound(node.dualBound, node.exactDualBound)
            refreshDualBound()
            checkGapClosed()?.let { return emit(it) }
            charged = true
            stats.nodesProcessed++
            sliceProcessed++
            nodesSinceRestart++
            if (node.depth > stats.maxDepth) stats.maxDepth = node.depth
            return transition(processNode(node, stop, sliceStop, shouldPauseLp, evaluated))
        }

        private fun transition(outcome: NodeOutcome): SearchStep = when (outcome) {
            NodeOutcome.Continue -> SearchStep.Next
            NodeOutcome.PauseSlice -> SearchStep.Pause
            NodeOutcome.Check -> inspect(evaluated.point.check(node, sliceStop))
            is NodeOutcome.Done -> emit(outcome.terminal)
        }

        private fun inspect(result: BnbIncumbentCheck): SearchStep {
            check = result
            return when (result) {
                is BnbIncumbentCheck.Feasible -> SearchStep.Candidate
                BnbIncumbentCheck.Infeasible -> SearchStep.Refuted
                is BnbIncumbentCheck.Unbounded -> emit(shared.finishDirect(BnbTerminal.Unbounded(result.witness)))
                BnbIncumbentCheck.Paused -> SearchStep.Pause
                is BnbIncumbentCheck.Indeterminate -> transition(interruptNode(result.reason, stop, sliceStop))
                is BnbIncumbentCheck.UnresolvedLeaf -> SearchStep.Unresolved
                is BnbIncumbentCheck.NeedsBranching -> SearchStep.Split
            }
        }

        override fun accept(): SearchStep {
            val candidate = check as BnbIncumbentCheck.Feasible
            acceptIncumbent(candidate.objective, candidate.exactObjective, candidate.witness)
            if (adapter.isSatisfactionComplete()) {
                return emit(
                    shared.finishDirect(
                        BnbTerminal.Optimal(
                            objective = candidate.objective,
                            exactObjective = candidate.exactObjective,
                            witness = candidate.witness,
                            dualBound = candidate.objective,
                            exactDualBound = candidate.exactObjective,
                            gapClosed = false,
                        ),
                    ),
                )
            }
            val cutoff = shared.effectiveCutoffInfo(adapter)
            if (pruneByBound(node, evaluated.point, evaluated.bound, evaluated.exactBound, cutoff)) {
                return SearchStep.Next
            }
            if (candidate.canCloseLeaf) {
                adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = evaluated.point.exactEvidence)
                return SearchStep.Next
            }
            return candidate.followUp?.let(::inspect) ?: SearchStep.Split
        }

        override fun split(): SearchStep {
            val point = evaluated.point
            val branch = (check as? BnbIncumbentCheck.NeedsBranching)?.branch
            if (branch != null) {
                if (branch.children.isEmpty()) {
                    stats.unresolvedLeaves++
                    return emit(shared.finishStopped(TerminationReason.BudgetExhausted))
                }
                stats.adapterDecisions++
                enqueueBranch(
                    node, branch, evaluated.bound, evaluated.exactBound,
                    point.warmBasis, point.objective, evaluated.cap,
                )
                return SearchStep.Next
            }
            val selection = if (point.isFallback || adapter !is BnbBranchColumns) {
                BranchSelection.None
            } else {
                brancher.select(node, point, adapter, stats, sliceStop)
            }
            return transition(
                applySelection(
                    node, point, evaluated.bound, evaluated.exactBound, evaluated.cap, selection, stop, sliceStop,
                ),
            )
        }

        override fun refuted(): SearchStep {
            noteCutoffDependency()
            stats.prunedByInfeasibility++
            adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = null)
            return SearchStep.Next
        }

        override fun unresolved(): SearchStep {
            val leaf = check as BnbIncumbentCheck.UnresolvedLeaf
            return transition(
                leaveUnresolved(
                    node, minOf(evaluated.bound, leaf.bound), leaf.exactBound ?: evaluated.exactBound, leaf.reason,
                ),
            )
        }

        override fun release(retry: Boolean) {
            if (retry && charged) {
                stats.nodesProcessed--
                sliceProcessed--
                nodesSinceRestart--
            }
            charged = false
            frontier.release(if (retry) node else null)
        }

        override fun afterNode(): SearchStep {
            refreshDualBound()
            return checkGapClosed()?.let(::emit) ?: SearchStep.Next
        }

        override fun exhausted(): BnbTerminal = shared.finishExhausted(adapter)

        override fun pause(): BnbTerminal? {
            frontier.pause()
            return null
        }
    }

    private class EvaluatedPoint {
        lateinit var point: BnbNodePoint
        var bound = Double.NEGATIVE_INFINITY
        var exactBound: BigFraction? = null
        var cap = Double.POSITIVE_INFINITY
    }

    private sealed interface NodeOutcome {
        data object Check : NodeOutcome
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
        evaluated: EvaluatedPoint,
    ): NodeOutcome {
        // Propagation can cap the bound a cutoff-dependent relaxation may publish.
        var syncDualBoundCap = node.dualBoundCap
        when (val prop = adapter.syncToNode(node, sliceStop)) {
            is BnbPropagationOutcome.Infeasible -> {
                noteCutoffDependency()
                stats.prunedByPropagation++
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = prop.evidence)
                return NodeOutcome.Continue
            }
            BnbPropagationOutcome.Paused -> return NodeOutcome.PauseSlice
            is BnbPropagationOutcome.Indeterminate -> return interruptNode(prop.reason, stop, sliceStop)
            is BnbPropagationOutcome.Consistent -> {
                if (prop.dualBoundCap.isFinite()) {
                    syncDualBoundCap = minOf(syncDualBoundCap, prop.dualBoundCap)
                }
            }
        }

        // Some Boolean guards must be decided before the theory can evaluate this node.
        adapter.beforeEvaluation(node, sliceStop)?.let { branch ->
            if (branch.children.isEmpty()) {
                return interruptNode(TerminationReason.BudgetExhausted, stop, sliceStop)
            }
            return branchUnsolved(node, branch, node.warmBasis)
        }

        val evaluation = when (adapter) {
            is BnbTheoryAdapter -> adapter.evaluateNode(node, stop, shouldPauseLp)
            is BnbLpAdapter ->
                evaluateLp(adapter, node, stop, sliceStop, shouldPauseLp) ?: return NodeOutcome.PauseSlice
        }
        when (evaluation) {
            is BnbNodeEvaluation.Refuted -> {
                noteCutoffDependency()
                stats.prunedByInfeasibility++
                // Observe large gain for pseudocost update when a branch makes the child infeasible.
                if (node.branchColumn >= 0 && node.parentLpObjective.isFinite()) {
                    val avg = maxOf(pseudocosts.globalAvgDown(), pseudocosts.globalAvgUp())
                    val infGain = if (avg > 0.0) avg * 2.0 else DEFAULT_PSEUDOCOST
                    pseudocosts.observe(node.branchColumn, node.branchUpper, infGain, node.branchFraction)
                }
                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = evaluation.evidence)
                return NodeOutcome.Continue
            }

            is BnbLpRay -> return resolveRay(node, evaluation, node.dualBound, node.exactDualBound, stop, sliceStop)

            is BnbNodeEvaluation.Paused -> {
                if (!stop()) return NodeOutcome.PauseSlice
                stats.unresolvedLeaves++
                return NodeOutcome.Done(shared.finishStopped(evaluation.reason))
            }

            is BnbNodeEvaluation.Stopped -> {
                if (!stop() && (sliceStop() || shouldPauseLp?.invoke() == true)) return NodeOutcome.PauseSlice
                stats.unresolvedLeaves++
                return NodeOutcome.Done(shared.finishStopped(evaluation.reason))
            }

            is BnbNodePoint -> {
                if (!evaluation.isFallback && node.branchColumn >= 0 &&
                    node.parentLpObjective.isFinite() && evaluation.objective.isFinite()
                ) {
                    val delta = evaluation.objective - node.parentLpObjective
                    pseudocosts.observe(node.branchColumn, node.branchUpper, delta, node.branchFraction)
                }

                val rawBound = maxOf(
                    node.dualBound,
                    effectiveDualBound(
                        evaluation.certifiedBound,
                        adapter.integralObjective,
                        config.boundPruningTolerance,
                    ),
                )
                val cappedByRc = syncDualBoundCap.isFinite() && rawBound > syncDualBoundCap
                var nodeBound = if (cappedByRc) syncDualBoundCap else rawBound
                var nodeExactBound = if (cappedByRc) {
                    null
                } else {
                    strongerExactBound(node.exactDualBound, evaluation.exactBound)
                }
                frontier.updateBound(nodeBound, nodeExactBound)
                refreshDualBound()

                val cutoffInfo = shared.effectiveCutoffInfo(adapter)
                if (pruneByBound(node, evaluation, nodeBound, nodeExactBound, cutoffInfo)) return NodeOutcome.Continue
                checkGapClosed()?.let { done ->
                    adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = evaluation.exactEvidence)
                    return NodeOutcome.Done(done)
                }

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
                            return interruptNode(imported.reason, stop, sliceStop)
                        BnbPropagationOutcome.Paused -> return NodeOutcome.PauseSlice
                        is BnbPropagationOutcome.Consistent -> Unit
                    }
                }

                var nodeDualBoundCap = syncDualBoundCap
                if (evaluation is BnbLpPoint && !evaluation.result.isFallback && cutoffInfo.cutoff.isFinite()) {
                    val fix = evaluation.adapter.applyReducedCostFixing(
                        node, evaluation.result, cutoffInfo.cutoff, sliceStop,
                    )
                    when (fix) {
                        is BnbPropagationOutcome.Infeasible -> {
                            shared.recordExternalPrune(cutoffInfo)
                            stats.prunedByBound++
                            adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = fix.evidence)
                            return NodeOutcome.Continue
                        }
                        is BnbPropagationOutcome.Indeterminate ->
                            return interruptNode(fix.reason, stop, sliceStop)
                        BnbPropagationOutcome.Paused -> return NodeOutcome.PauseSlice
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

                var point: BnbNodePoint = evaluation
                if (evaluation is BnbLpPoint && !evaluation.result.isFallback && !stop()) {
                    val separated = evaluation.adapter.separateNodeCuts(node, evaluation.result, sliceStop)
                    if (separated !== evaluation.result) {
                        stats.totalLpIterations += separated.iterations
                        if (node.depth > 0) stats.nonRootLpIterations += separated.iterations
                        when (separated) {
                            is BnbNodeLpResult.Infeasible -> {
                                noteCutoffDependency()
                                stats.prunedByInfeasibility++
                                adapter.onNodeClosed(node, prunedByBound = false, exactEvidence = separated.evidence)
                                return NodeOutcome.Continue
                            }
                            is BnbNodeLpResult.Unbounded -> return resolveRay(
                                node, BnbLpRay(evaluation.adapter, separated), nodeBound, nodeExactBound,
                                stop, sliceStop,
                            )
                            is BnbNodeLpResult.Indeterminate -> {
                                if (!stop() && (separated.paused || sliceStop() || shouldPauseLp?.invoke() == true)) {
                                    return NodeOutcome.PauseSlice
                                }
                                stats.unresolvedLeaves++
                                return NodeOutcome.Done(shared.finishStopped(separated.reason))
                            }
                            is BnbNodeLpResult.Optimal -> {
                                point = BnbLpPoint(evaluation.adapter, separated)
                                val sepRawBound = maxOf(
                                    nodeBound,
                                    effectiveDualBound(
                                        point.certifiedBound,
                                        adapter.integralObjective,
                                        config.boundPruningTolerance,
                                    ),
                                )
                                val sepCapped = nodeDualBoundCap.isFinite() && sepRawBound > nodeDualBoundCap
                                nodeBound = if (sepCapped) nodeDualBoundCap else sepRawBound
                                nodeExactBound = if (sepCapped) {
                                    null
                                } else {
                                    strongerExactBound(nodeExactBound, point.exactBound)
                                }
                                frontier.updateBound(nodeBound, nodeExactBound)
                                refreshDualBound()
                                if (pruneByBound(
                                        node, point, nodeBound, nodeExactBound, shared.effectiveCutoffInfo(adapter),
                                    )
                                ) {
                                    return NodeOutcome.Continue
                                }
                                checkGapClosed()?.let { done ->
                                    adapter.onNodeClosed(
                                        node, prunedByBound = true, exactEvidence = point.exactEvidence,
                                    )
                                    return NodeOutcome.Done(done)
                                }
                            }
                        }
                    }
                }

                evaluated.point = point
                evaluated.bound = nodeBound
                evaluated.exactBound = nodeExactBound
                evaluated.cap = nodeDualBoundCap
                return NodeOutcome.Check
            }
        }
    }

    private fun evaluateLp(
        adapter: BnbLpAdapter,
        node: BnbNode,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
        shouldPauseLp: (() -> Boolean)?,
    ): BnbNodeEvaluation? {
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

        if (node.depth == 0 && config.rootCutRounds && lpResult is BnbNodeLpResult.Optimal &&
            !lpResult.isFallback
        ) {
            if (sliceStop() && !stop()) {
                if (adapter.deferRootCutsForNextSlice()) return null
            } else if (!stop()) {
                val tightened = adapter.separateRootCuts(node, lpResult, sliceStop)
                if (tightened !== lpResult) {
                    lpResult = tightened
                    stats.totalLpIterations += tightened.iterations
                }
            }
        }
        return adapter.evaluation(lpResult)
    }

    private fun resolveRay(
        node: BnbNode,
        ray: BnbLpRay,
        bound: Double,
        exactBound: BigFraction?,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
    ): NodeOutcome {
        val confirmed = ray.adapter.checkUnbounded(node, ray.result, sliceStop)
        if (confirmed != null) {
            return NodeOutcome.Done(shared.finishDirect(BnbTerminal.Unbounded(confirmed)))
        }
        ray.adapter.unboundedIncumbent(node, ray.result, sliceStop)?.let {
            acceptIncumbent(it.objective, it.exactObjective, it.witness)
        }
        val relaxationBranch = ray.adapter.onUnboundedRelaxation(node, ray.result, sliceStop)
        if (relaxationBranch != null && relaxationBranch.children.isNotEmpty()) {
            return branchUnsolved(node, relaxationBranch, warmBasis = null)
        }
        if (sliceStop() && !stop()) return NodeOutcome.PauseSlice
        return leaveUnresolved(node, bound, exactBound, TerminationReason.Unsupported)
    }

    // The node waits for the next slice when only this one ran out, and ends the search otherwise.
    private fun interruptNode(
        reason: TerminationReason,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
    ): NodeOutcome {
        if (sliceStop() && !stop()) return NodeOutcome.PauseSlice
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
        point: BnbNodePoint,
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
        adapter.onNodeClosed(node, prunedByBound = true, exactEvidence = point.exactEvidence)
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun applySelection(
        node: BnbNode,
        point: BnbNodePoint,
        nodeBound: Double,
        nodeExactBound: BigFraction?,
        nodeDualBoundCap: Double,
        selection: BranchSelection,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
    ): NodeOutcome = when (selection) {
        BranchSelection.None -> {
            val fallback = point.fallback(node, sliceStop)
            if (fallback != null && fallback.children.isNotEmpty()) {
                stats.adapterDecisions++
                enqueueBranch(
                    node,
                    fallback,
                    nodeBound,
                    nodeExactBound,
                    point.warmBasis,
                    point.objective,
                    nodeDualBoundCap,
                )
                NodeOutcome.Continue
            } else if (sliceStop() && !stop()) {
                NodeOutcome.PauseSlice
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
                        node, tightened, nodeBound, nodeExactBound, point.warmBasis, point.objective,
                        nodeDualBoundCap,
                    )
                    frontier.tighten(child)
                    NodeOutcome.Continue
                } else if (selection.fallbackSplit != null) {
                    applySplit(node, point, nodeBound, nodeExactBound, nodeDualBoundCap, selection.fallbackSplit)
                } else {
                    applySelection(
                        node,
                        point,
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
            applySplit(node, point, nodeBound, nodeExactBound, nodeDualBoundCap, selection)
    }

    private fun applySplit(
        node: BnbNode,
        point: BnbNodePoint,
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
        val children = point.split(node, selection)
        if (children.isEmpty()) {
            stats.unresolvedLeaves++
            return NodeOutcome.Done(shared.finishStopped(TerminationReason.BudgetExhausted))
        }
        val branch = BnbBranch(children, selection.source, selection.column)
        enqueueBranch(node, branch, nodeBound, nodeExactBound, point.warmBasis, point.objective, nodeDualBoundCap)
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
        decision = spec.decision,
        dualBoundCap = minOf(dualBoundCap, spec.dualBoundCap),
        ownerSlotId = frontier.workerId,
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
        frontier.split(
            branch,
            child = { spec ->
                childNode(
                    parent, spec, parentDualBound, parentExactDualBound, warmBasis, parentLpObjective,
                    parentDualBoundCap,
                )
            },
            register = { nodes -> adapter.onNodeSplit(parent, branch, nodes) },
        )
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

    override fun close() = frontier.close()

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
