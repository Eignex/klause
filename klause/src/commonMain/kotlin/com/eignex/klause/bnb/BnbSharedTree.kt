package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.result.TerminationReason
import com.eignex.util.concurrent.Mutex
import com.eignex.util.concurrent.guarded
import com.eignex.util.numbers.BigFraction

internal data class BnbCutoffInfo(
    val cutoff: Double,
    val exactCutoff: BigFraction?,
    val externalTighter: Boolean,
)

internal sealed interface BnbClaimResult {
    data class Node(val node: BnbNode, val stolen: Boolean, val fromPlunge: Boolean = false) : BnbClaimResult
    data object Wait : BnbClaimResult
    data object Exhausted : BnbClaimResult
    data class Terminated(val terminal: BnbTerminal) : BnbClaimResult
}

internal data class ParallelBnbResult(
    val terminal: BnbTerminal,
    val stats: BnbStats,
    val workerStats: List<BnbStats>,
    val globalDualBound: Double,
    val globalExactDualBound: BigFraction?,
)

// Structural LP column-layout identity for sharing one `BnbSharedTree` safely across parallel workers.
// Two adapters may steal nodes from the same tree only when every column index refers to the same variable,
// polarity, and arithmetic mode.
internal class BnbTreeLayoutKey(
    val numColumns: Int,
    val numericalMode: Boolean,
    val satisfactionOnly: Boolean,
    private val colVarId: IntArray,
    private val colIsBool: BooleanArray,
    private val colRealId: IntArray,
    private val colRealSign: IntArray,
) {
    private val cachedHash: Int = run {
        var h = numColumns
        h = 31 * h + if (numericalMode) 1 else 0
        h = 31 * h + if (satisfactionOnly) 1 else 0
        h = 31 * h + colVarId.contentHashCode()
        h = 31 * h + colIsBool.contentHashCode()
        h = 31 * h + colRealId.contentHashCode()
        h = 31 * h + colRealSign.contentHashCode()
        h
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is BnbTreeLayoutKey) return false
        return cachedHash == other.cachedHash &&
            numColumns == other.numColumns &&
            numericalMode == other.numericalMode &&
            satisfactionOnly == other.satisfactionOnly &&
            colVarId.contentEquals(other.colVarId) &&
            colIsBool.contentEquals(other.colIsBool) &&
            colRealId.contentEquals(other.colRealId) &&
            colRealSign.contentEquals(other.colRealSign)
    }

    override fun hashCode(): Int = cachedHash
}

// Per-portfolio registry mapping compatible LP column layouts to a single work-stealing `BnbSharedTree`.
// Trees are scoped to one portfolio invocation via `beginInvocation`/`endInvocation` so a cancelled run's
// terminal state never leaks into a subsequent invocation of the same portfolio.
internal class SharedBnbTrees(private val lock: Mutex = Mutex(true)) {
    private class Entry(val key: BnbTreeLayoutKey, val tree: BnbSharedTree)

    private var generation: Long = 0L
    private val entries = ArrayList<Entry>()

    fun beginInvocation(): Long = lock.guarded {
        entries.clear()
        ++generation
    }

    fun endInvocation(token: Long) = lock.guarded {
        if (generation == token) {
            entries.clear()
        }
    }

    fun getOrCreate(key: BnbTreeLayoutKey, config: BnbConfig): BnbSharedTree = lock.guarded {
        for (entry in entries) {
            if (entry.key == key) return@guarded entry.tree
        }
        val created = BnbSharedTree(
            dfsTieBreak = config.dfsTieBreak,
            reliabilityThreshold = config.reliabilityThreshold,
            integralityTolerance = config.integralityTolerance,
            boundPruningTolerance = config.boundPruningTolerance,
            concurrent = true,
        )
        entries.add(Entry(key, created))
        created
    }
}

// Work-stealing branch-and-bound coordinator shared by one or more `BnbEngine` workers.
//
// In single-threaded mode (`concurrent = false`), `lock` is a zero-cost `NoopMutex`, preserving exact
// single-threaded determinism. In multi-threaded mode (`concurrent = true`), all open-node frontier
// operations, active-worker dual bounds, incumbent/cutoff updates, shared global root bounds/cuts,
// and terminal transitions synchronize cleanly under `lock`, while each worker keeps its LP driver,
// LU factorization, and CP trail private.
internal class BnbSharedTree(
    dfsTieBreak: Boolean = false,
    reliabilityThreshold: Int = 8,
    integralityTolerance: Double = lpIntegralityTolerance(),
    private val boundPruningTolerance: Double = bnbBoundPruningTolerance(),
    val concurrent: Boolean = false,
    val pseudocosts: PseudocostStore = PseudocostStore(
        reliabilityThreshold,
        integralityTolerance,
        Mutex(concurrent),
    ),
    private val onTerminal: (() -> Unit)? = null,
) {
    internal class WorkerSlot(val id: Int) {
        var registered: Boolean = true
        var active: Boolean = false
        var activeDualBound: Double = Double.POSITIVE_INFINITY
        var activeExactDualBound: BigFraction? = null
        var plungeNode: BnbNode? = null
    }

    private val lock: Mutex = Mutex(concurrent)
    val tree = BnbTree(dfsTieBreak)

    private var rootInitialized: Boolean = false
    private var nextSlotId: Int = 0
    private val slots = ArrayList<WorkerSlot>()
    private var activeCount: Int = 0
    private var pendingPlungeCount: Int = 0

    private var appliedGapPrune: Boolean = false
    private var gapFloor: Double = Double.POSITIVE_INFINITY
    private var gapExactFloor: BigFraction? = null
    private var boundPruneFloor: Double = Double.POSITIVE_INFINITY
    private var boundPruneExactFloor: BigFraction? = null
    private var prunedByExternalCutoff: Boolean = false
    private var minExternalCutoffApplied: Double = Double.POSITIVE_INFINITY
    private var minExternalExactCutoffApplied: BigFraction? = null
    private var externalPruneMissingExact: Boolean = false
    private var lastPrunedCutoff: Double = Double.POSITIVE_INFINITY
    private var lastPrunedExactCutoff: BigFraction? = null
    private var unresolvedLeaves: Long = 0L
    private var unresolvedBound: Double = Double.POSITIVE_INFINITY
    private var unresolvedExactBound: BigFraction? = null
    private var unresolvedReason: TerminationReason = TerminationReason.RepresentationDeclined

    private var _incumbentObjective: Double = Double.POSITIVE_INFINITY
    private var _exactIncumbentObjective: BigFraction? = null
    private var _incumbentWitness: Any? = null
    private var _terminal: BnbTerminal? = null

    private val sharedRootBounds = ArrayList<Pair<Int, BnbBoundChange>>()
    private val sharedGlobalCuts = ArrayList<Pair<Int, LpScopedRow>>()

    val incumbentObjective: Double get() = lock.guarded { _incumbentObjective }
    val exactIncumbentObjective: BigFraction? get() = lock.guarded { _exactIncumbentObjective }
    val incumbentWitness: Any? get() = lock.guarded { _incumbentWitness }
    val terminal: BnbTerminal? get() = lock.guarded { _terminal }
    val globalDualBound: Double get() = lock.guarded { tree.globalDualBound }
    val globalExactDualBound: BigFraction? get() = lock.guarded { tree.globalExactDualBound }
    val openCount: Int get() = lock.guarded { tree.openCount }
    val pendingNodes: Long get() = lock.guarded { tree.openCount.toLong() + pendingPlungeCount }

    fun registerWorker(): WorkerSlot = lock.guarded {
        val slot = WorkerSlot(nextSlotId++)
        slots.add(slot)
        slot
    }

    fun unregisterWorker(slot: WorkerSlot) = lock.guarded {
        if (!slot.registered) return@guarded
        slot.registered = false
        slot.plungeNode?.let {
            tree.push(it)
            slot.plungeNode = null
            pendingPlungeCount--
        }
        if (slot.active) {
            slot.active = false
            activeCount--
            slot.activeDualBound = Double.POSITIVE_INFINITY
            slot.activeExactDualBound = null
        }
        slots.remove(slot)
    }

    fun allocateId(): Long = lock.guarded { tree.allocateId() }

    fun pushOpen(node: BnbNode) = lock.guarded {
        tree.push(node)
    }

    fun releasePlunge(slot: WorkerSlot): Boolean = lock.guarded {
        val plunge = slot.plungeNode ?: return@guarded false
        slot.plungeNode = null
        pendingPlungeCount--
        tree.push(plunge)
        true
    }

    // Claim the next node for `slot`: prefer its own local plunge child for warm-start LU reuse,
    // initialize root once across all workers, else steal best-bound from the shared open heap or
    // another worker's unstarted plunge child.
    @Suppress("ReturnCount")
    fun claimNext(slot: WorkerSlot): BnbClaimResult = lock.guarded {
        _terminal?.let { return@guarded BnbClaimResult.Terminated(it) }
        val localPlunge = slot.plungeNode
        if (localPlunge != null) {
            slot.plungeNode = null
            pendingPlungeCount--
            activateSlot(slot, localPlunge)
            return@guarded BnbClaimResult.Node(localPlunge, stolen = false, fromPlunge = true)
        }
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
                ownerSlotId = slot.id,
            )
            activateSlot(slot, root)
            return@guarded BnbClaimResult.Node(root, stolen = false, fromPlunge = false)
        }
        val popped = tree.stealBestBound()
        if (popped != null) {
            activateSlot(slot, popped)
            val stolen = popped.ownerSlotId >= 0 && popped.ownerSlotId != slot.id
            return@guarded BnbClaimResult.Node(popped, stolen = stolen, fromPlunge = false)
        }
        if (pendingPlungeCount > 0) {
            for (other in slots) {
                val stolenPlunge = other.plungeNode ?: continue
                other.plungeNode = null
                pendingPlungeCount--
                activateSlot(slot, stolenPlunge)
                return@guarded BnbClaimResult.Node(stolenPlunge, stolen = other !== slot, fromPlunge = false)
            }
        }
        if (activeCount > 0) {
            return@guarded BnbClaimResult.Wait
        }
        BnbClaimResult.Exhausted
    }

    private fun activateSlot(slot: WorkerSlot, node: BnbNode) {
        if (!slot.active) {
            slot.active = true
            activeCount++
        }
        slot.activeDualBound = node.dualBound
        slot.activeExactDualBound = node.exactDualBound
    }

    fun updateActiveBound(slot: WorkerSlot, bound: Double, exactBound: BigFraction?) = lock.guarded {
        if (slot.active) {
            slot.activeDualBound = bound
            slot.activeExactDualBound = exactBound
        }
    }

    fun releaseActive(slot: WorkerSlot, requeueNode: BnbNode? = null) = lock.guarded {
        if (requeueNode != null && _terminal == null) {
            tree.push(requeueNode)
        }
        if (slot.active) {
            slot.active = false
            activeCount--
            slot.activeDualBound = Double.POSITIVE_INFINITY
            slot.activeExactDualBound = null
        }
    }

    fun enqueueChildren(
        slot: WorkerSlot,
        nodes: List<BnbNode>,
        plungeCandidate: BnbNode?,
    ): Long = lock.guarded {
        for (child in nodes) {
            if (child === plungeCandidate) {
                slot.plungeNode?.let {
                    tree.push(it)
                    pendingPlungeCount--
                }
                slot.plungeNode = child
                pendingPlungeCount++
            } else {
                tree.push(child)
            }
        }
        tree.openCount.toLong() + pendingPlungeCount.toLong()
    }

    fun setPlungeNode(slot: WorkerSlot, node: BnbNode) = lock.guarded {
        slot.plungeNode?.let {
            tree.push(it)
            pendingPlungeCount--
        }
        slot.plungeNode = node
        pendingPlungeCount++
    }

    fun hasStealableWork(): Boolean = lock.guarded {
        !tree.isEmpty || pendingPlungeCount > 0 || !rootInitialized
    }

    fun isExhaustedIdle(): Boolean = lock.guarded {
        rootInitialized && tree.isEmpty && pendingPlungeCount == 0 && activeCount == 0
    }

    fun acceptIncumbent(
        objective: Double,
        exactObjective: BigFraction?,
        witness: Any,
        adapter: BnbNodeAdapter,
        onPruned: (BnbNode, Boolean, Double, BigFraction?) -> Unit,
    ): Boolean {
        val accepted = lock.guarded {
            val better = when {
                !_incumbentObjective.isFinite() -> true
                exactObjective != null && _exactIncumbentObjective != null ->
                    exactObjective < checkNotNull(_exactIncumbentObjective)
                else -> objective < _incumbentObjective - boundPruningTolerance
            }
            if (!better) return@guarded false
            _incumbentObjective = objective
            _exactIncumbentObjective = exactObjective
            _incumbentWitness = witness
            true
        }
        if (!accepted) return false
        adapter.onIncumbentFound(objective, exactObjective, witness)
        val info = effectiveCutoffInfo(adapter)
        val pruned = pruneOpenTree(info, adapter, onPruned)
        if (pruned > 0) refreshDualBound(adapter)
        return true
    }

    fun effectiveCutoffInfo(adapter: BnbNodeAdapter): BnbCutoffInfo {
        val external = adapter.externalIncumbentCutoff()
        val externalExact = adapter.externalIncumbentExactCutoff()
        return lock.guarded {
            val local = _incumbentObjective
            val localExact = _exactIncumbentObjective
            val externalTighter = isStrictlyTighter(external, externalExact, local, localExact)
            if (externalTighter) {
                BnbCutoffInfo(external, externalExact, externalTighter = true)
            } else {
                BnbCutoffInfo(local, localExact, externalTighter = false)
            }
        }
    }

    fun shouldPruneOpenTree(info: BnbCutoffInfo): Boolean = lock.guarded {
        if (!info.cutoff.isFinite() && info.exactCutoff == null) return@guarded false
        if (info.cutoff < lastPrunedCutoff) return@guarded true
        val ex = info.exactCutoff
        val lastEx = lastPrunedExactCutoff
        ex != null && (lastEx == null || ex < lastEx)
    }

    fun pruneOpenTree(
        info: BnbCutoffInfo,
        adapter: BnbNodeAdapter,
        onPruned: (node: BnbNode, viaGapOnly: Boolean, bound: Double, exactBound: BigFraction?) -> Unit,
    ): Int {
        if (!info.cutoff.isFinite() && info.exactCutoff == null) return 0
        val prunedNodes = ArrayList<Pair<BnbNode, Boolean>>()
        lock.guarded {
            lastPrunedCutoff = minOf(lastPrunedCutoff, info.cutoff)
            info.exactCutoff?.let { ex ->
                val prev = lastPrunedExactCutoff
                if (prev == null || ex < prev) lastPrunedExactCutoff = ex
            }
            tree.pruneWhere(
                predicate = { node ->
                    isBoundPruned(
                        node.dualBound,
                        node.exactDualBound,
                        info.cutoff,
                        info.exactCutoff,
                        boundPruningTolerance,
                    ) || adapter.closesGap(info.cutoff, info.exactCutoff, node.dualBound, node.exactDualBound)
                },
                onPruned = { node ->
                    val exactOrBound = isBoundPruned(
                        node.dualBound,
                        node.exactDualBound,
                        info.cutoff,
                        info.exactCutoff,
                        boundPruningTolerance,
                    )
                    val viaGapOnly = !exactOrBound
                    recordPruneLocked(info, node.dualBound, node.exactDualBound, viaGapOnly)
                    prunedNodes.add(node to viaGapOnly)
                },
            )
        }
        for ((node, viaGapOnly) in prunedNodes) {
            onPruned(node, viaGapOnly, node.dualBound, node.exactDualBound)
        }
        return prunedNodes.size
    }

    fun pruneWhere(
        predicate: (BnbNode) -> Boolean,
        cutoffOnPrune: BnbCutoffInfo? = null,
        onPruned: (BnbNode) -> Unit,
    ): Int {
        val prunedNodes = ArrayList<BnbNode>()
        lock.guarded {
            tree.pruneWhere(predicate) { node ->
                prunedNodes.add(node)
            }
            if (prunedNodes.isNotEmpty() && cutoffOnPrune != null) {
                recordExternalPruneLocked(cutoffOnPrune)
            }
        }
        for (node in prunedNodes) onPruned(node)
        return prunedNodes.size
    }

    fun raiseOpenDualBounds(floor: Double, exactFloor: BigFraction?, slot: WorkerSlot): Boolean = lock.guarded {
        var changed = tree.raiseOpenDualBounds(floor, exactFloor)
        val plunge = slot.plungeNode
        if (plunge != null && plunge.raiseDualBound(floor, exactFloor)) changed = true
        changed
    }

    fun recordExternalPrune(info: BnbCutoffInfo) = lock.guarded {
        recordExternalPruneLocked(info)
    }

    private fun recordExternalPruneLocked(info: BnbCutoffInfo) {
        if (info.externalTighter) {
            prunedByExternalCutoff = true
            minExternalCutoffApplied = minOf(minExternalCutoffApplied, info.cutoff)
            val ex = info.exactCutoff
            if (ex != null) {
                val prev = minExternalExactCutoffApplied
                if (prev == null || ex < prev) minExternalExactCutoffApplied = ex
            } else {
                externalPruneMissingExact = true
            }
        }
    }

    fun recordPrune(
        info: BnbCutoffInfo,
        nodeBound: Double,
        nodeExactBound: BigFraction?,
        viaGapOnly: Boolean,
    ) = lock.guarded {
        recordPruneLocked(info, nodeBound, nodeExactBound, viaGapOnly)
    }

    private fun recordPruneLocked(
        info: BnbCutoffInfo,
        nodeBound: Double,
        nodeExactBound: BigFraction?,
        viaGapOnly: Boolean,
    ) {
        recordExternalPruneLocked(info)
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

    fun recordUnresolvedLeaf(bound: Double, exactBound: BigFraction?, reason: TerminationReason) = lock.guarded {
        unresolvedLeaves++
        unresolvedReason = reason
        if (bound < unresolvedBound) {
            unresolvedBound = bound
            unresolvedExactBound = exactBound
        } else if (bound == unresolvedBound) {
            unresolvedExactBound = weakerExactBound(unresolvedExactBound, exactBound)
        }
    }

    fun refreshDualBound(adapter: BnbNodeAdapter) {
        var improved = false
        var newBound = Double.NEGATIVE_INFINITY
        var newExact: BigFraction? = null
        lock.guarded {
            if (_terminal != null) return@guarded
            var combinedActive = Double.POSITIVE_INFINITY
            var combinedExact: BigFraction? = null
            var hasFiniteActive = false
            fun foldBound(bound: Double, exact: BigFraction?) {
                val safeExact = if (bound == Double.NEGATIVE_INFINITY || bound.isNaN()) null else exact
                if (!hasFiniteActive) {
                    combinedActive = bound
                    combinedExact = safeExact
                    hasFiniteActive = true
                } else {
                    if (bound < combinedActive) combinedActive = bound
                    combinedExact = weakerExactBound(combinedExact, safeExact)
                }
            }
            for (slot in slots) {
                if (slot.active) foldBound(slot.activeDualBound, slot.activeExactDualBound)
                slot.plungeNode?.let { foldBound(it.dualBound, it.exactDualBound) }
            }
            if (unresolvedLeaves > 0L) foldBound(unresolvedBound, unresolvedExactBound)
            // Cap the published lower bound by the known feasible objective and every non-infeasible prune floor
            // once search has started or open work exists.
            if (!tree.isEmpty || hasFiniteActive || rootInitialized) {
                foldKnownFloors(::foldBound)
            }
            if (!hasFiniteActive) {
                combinedActive = Double.POSITIVE_INFINITY
                combinedExact = null
            }
            if (tree.refreshDualBound(combinedActive, combinedExact)) {
                improved = true
                newBound = tree.globalDualBound
                newExact = tree.globalExactDualBound
            }
        }
        if (improved) {
            adapter.onDualBoundImproved(newBound, newExact)
        }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    fun checkGapClosed(adapter: BnbNodeAdapter): BnbTerminal? {
        val extCutoff = adapter.externalIncumbentCutoff()
        val extExactCutoff = adapter.externalIncumbentExactCutoff()
        return lock.guarded {
            _terminal?.let { return@guarded it }
            val witness = _incumbentWitness ?: return@guarded null
            if (!_incumbentObjective.isFinite() && _exactIncumbentObjective == null) return@guarded null
            if (isStrictlyTighter(extCutoff, extExactCutoff, _incumbentObjective, _exactIncumbentObjective)) {
                return@guarded null
            }
            if (externalPruneDominatesLocal()) return@guarded null
            val bound = tree.globalDualBound
            val exactBound = tree.globalExactDualBound
            if (!bound.isFinite() && exactBound == null) return@guarded null
            val boundClosed = isBoundPruned(
                bound,
                exactBound,
                _incumbentObjective,
                _exactIncumbentObjective,
                boundPruningTolerance,
            )
            val gapClosedNow = !boundClosed &&
                adapter.closesGap(_incumbentObjective, _exactIncumbentObjective, bound, exactBound)
            if (!boundClosed && !gapClosedNow) return@guarded null
            val isGapClosed = (
                appliedGapPrune &&
                    isStrictlyTighter(gapFloor, gapExactFloor, _incumbentObjective, _exactIncumbentObjective)
                ) || gapClosedNow
            val effBound = minOf(bound, gapFloor, boundPruneFloor, _incumbentObjective)
            val effExact = weakerExactAtFloor(
                floor = effBound,
                treeBound = bound,
                treeExact = exactBound,
                includeTree = true,
                includeIncumbent = true,
            )
            val result = BnbTerminal.Optimal(
                objective = _incumbentObjective,
                exactObjective = _exactIncumbentObjective,
                witness = witness,
                dualBound = effBound,
                exactDualBound = effExact,
                gapClosed = isGapClosed,
            )
            _terminal = result
            clearOpenFrontierLocked()
            onTerminal?.invoke()
            result
        }
    }

    fun finishDirect(result: BnbTerminal): BnbTerminal = lock.guarded {
        _terminal?.let { return@guarded it }
        _terminal = result
        if (result !is BnbTerminal.Stopped) {
            clearOpenFrontierLocked()
        }
        onTerminal?.invoke()
        result
    }

    fun finishRootInfeasible(adapter: BnbNodeAdapter): BnbTerminal {
        val cutoffInfo = effectiveCutoffInfo(adapter)
        return lock.guarded {
            _terminal?.let { return@guarded it }
            if (cutoffInfo.externalTighter) {
                recordExternalPruneLocked(cutoffInfo)
            }
            clearOpenFrontierLocked()
            finishExhaustedLocked(adapter, cutoffInfo)
        }
    }

    fun finishExhausted(adapter: BnbNodeAdapter): BnbTerminal {
        val cutoffInfo = if (adapter.mayDependOnExternalCutoff()) effectiveCutoffInfo(adapter) else null
        return lock.guarded {
            _terminal?.let { return@guarded it }
            finishExhaustedLocked(adapter, cutoffInfo)
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod")
    private fun finishExhaustedLocked(adapter: BnbNodeAdapter, cutoffInfo: BnbCutoffInfo?): BnbTerminal {
        if (adapter.mayDependOnExternalCutoff() && cutoffInfo != null && cutoffInfo.externalTighter) {
            recordExternalPruneLocked(cutoffInfo)
        }
        val witness = _incumbentWitness
        val externalDominates = externalPruneDominatesLocal()
        val hasLocalIncumbent = _incumbentObjective.isFinite() || _exactIncumbentObjective != null
        val unresolvedClosedByIncumbent = unresolvedLeaves > 0L && witness != null &&
            hasLocalIncumbent && (unresolvedBound.isFinite() || unresolvedExactBound != null) && !externalDominates && (
                isBoundPruned(
                    unresolvedBound,
                    unresolvedExactBound,
                    _incumbentObjective,
                    _exactIncumbentObjective,
                    boundPruningTolerance,
                ) ||
                    adapter.closesGap(
                        _incumbentObjective,
                        _exactIncumbentObjective,
                        unresolvedBound,
                        unresolvedExactBound,
                    )
                )
        val result = when {
            unresolvedLeaves > 0L && !unresolvedClosedByIncumbent -> BnbTerminal.Stopped(
                reason = unresolvedReason,
                incumbentObjective = _incumbentObjective.takeIf { it.isFinite() },
                exactIncumbentObjective = _exactIncumbentObjective,
                incumbentWitness = witness,
                dualBound = minOf(tree.globalDualBound, unresolvedBound),
                exactDualBound = when {
                    unresolvedBound < tree.globalDualBound -> unresolvedExactBound
                    tree.globalDualBound < unresolvedBound -> tree.globalExactDualBound
                    else -> weakerExactBound(tree.globalExactDualBound, unresolvedExactBound)
                },
            )
            unresolvedLeaves > 0L && unresolvedClosedByIncumbent -> {
                val bestWitness = requireNotNull(witness)
                val effDual = minOf(unresolvedBound, gapFloor, boundPruneFloor, _incumbentObjective)
                val viaGap = (
                    appliedGapPrune &&
                        isStrictlyTighter(gapFloor, gapExactFloor, _incumbentObjective, _exactIncumbentObjective)
                    ) || !isBoundPruned(
                    unresolvedBound,
                    unresolvedExactBound,
                    _incumbentObjective,
                    _exactIncumbentObjective,
                    boundPruningTolerance,
                )
                val effExact = weakerExactAtFloor(
                    floor = effDual,
                    includeIncumbent = true,
                    includeUnresolved = true,
                )
                BnbTerminal.Optimal(
                    objective = _incumbentObjective,
                    exactObjective = _exactIncumbentObjective,
                    witness = bestWitness,
                    dualBound = effDual,
                    exactDualBound = effExact,
                    gapClosed = viaGap,
                )
            }
            externalDominates -> {
                val effDual = minOf(gapFloor, boundPruneFloor, minExternalCutoffApplied)
                val extExact = if (externalPruneMissingExact) null else minExternalExactCutoffApplied
                val usedGap = appliedGapPrune &&
                    isStrictlyTighter(gapFloor, gapExactFloor, minExternalCutoffApplied, extExact)
                val effExact = weakerExactAtFloor(
                    floor = effDual,
                    includeExternal = true,
                )
                BnbTerminal.ExhaustedByCutoff(
                    cutoff = minExternalCutoffApplied,
                    dualBound = effDual,
                    exactDualBound = effExact,
                    gapClosed = usedGap,
                    incumbentObjective = _incumbentObjective.takeIf { it.isFinite() },
                    exactIncumbentObjective = _exactIncumbentObjective,
                    incumbentWitness = witness,
                )
            }
            witness != null && hasLocalIncumbent -> {
                val effDual = minOf(gapFloor, boundPruneFloor, _incumbentObjective)
                val usedGap = appliedGapPrune &&
                    isStrictlyTighter(gapFloor, gapExactFloor, _incumbentObjective, _exactIncumbentObjective)
                val effExact = weakerExactAtFloor(
                    floor = effDual,
                    includeIncumbent = true,
                )
                BnbTerminal.Optimal(
                    objective = _incumbentObjective,
                    exactObjective = _exactIncumbentObjective,
                    witness = witness,
                    dualBound = effDual,
                    exactDualBound = effExact,
                    gapClosed = usedGap,
                )
            }
            else -> BnbTerminal.Infeasible
        }
        _terminal = result
        onTerminal?.invoke()
        return result
    }

    fun finishStopped(reason: TerminationReason): BnbTerminal = lock.guarded {
        _terminal?.let { return@guarded it }
        val result = BnbTerminal.Stopped(
            reason = reason,
            incumbentObjective = _incumbentObjective.takeIf { it.isFinite() },
            exactIncumbentObjective = _exactIncumbentObjective,
            incumbentWitness = _incumbentWitness,
            dualBound = tree.globalDualBound,
            exactDualBound = tree.globalExactDualBound,
        )
        _terminal = result
        onTerminal?.invoke()
        result
    }

    private fun clearOpenFrontierLocked() {
        tree.clear()
        for (slot in slots) {
            if (slot.plungeNode != null) {
                slot.plungeNode = null
                pendingPlungeCount--
            }
        }
    }

    fun publishRootBounds(originSlotId: Int, bounds: List<BnbBoundChange>) {
        if (bounds.isEmpty()) return
        lock.guarded {
            for (b in bounds) sharedRootBounds.add(originSlotId to b)
        }
    }

    fun drainRootBounds(fromIndex: Int, excludeSlotId: Int): Pair<List<BnbBoundChange>, Int> = lock.guarded {
        val size = sharedRootBounds.size
        if (fromIndex >= size) return@guarded emptyList<BnbBoundChange>() to size
        val out = ArrayList<BnbBoundChange>()
        for (i in fromIndex until size) {
            val (origin, bound) = sharedRootBounds[i]
            if (origin != excludeSlotId) out.add(bound)
        }
        out to size
    }

    fun publishGlobalCuts(originSlotId: Int, rows: List<LpScopedRow>) {
        if (rows.isEmpty()) return
        lock.guarded {
            for (r in rows) sharedGlobalCuts.add(originSlotId to r)
        }
    }

    fun drainGlobalCuts(fromIndex: Int, excludeSlotId: Int): Pair<List<LpScopedRow>, Int> = lock.guarded {
        val size = sharedGlobalCuts.size
        if (fromIndex >= size) return@guarded emptyList<LpScopedRow>() to size
        val out = ArrayList<LpScopedRow>()
        for (i in fromIndex until size) {
            val (origin, row) = sharedGlobalCuts[i]
            if (origin != excludeSlotId) out.add(row)
        }
        out to size
    }

    private fun isStrictlyTighter(
        candidate: Double,
        candidateExact: BigFraction?,
        reference: Double,
        referenceExact: BigFraction?,
    ): Boolean = when {
        !candidate.isFinite() && candidateExact == null -> false
        !reference.isFinite() && referenceExact == null -> true
        candidateExact != null && referenceExact != null -> candidateExact < referenceExact
        else -> candidate < reference
    }

    private inline fun foldKnownFloors(fold: (Double, BigFraction?) -> Unit) {
        if (_incumbentObjective.isFinite() || _exactIncumbentObjective != null) {
            fold(_incumbentObjective, _exactIncumbentObjective)
        }
        if (appliedGapPrune) {
            fold(gapFloor, gapExactFloor)
        }
        if (boundPruneFloor.isFinite()) {
            fold(boundPruneFloor, boundPruneExactFloor)
        }
        if (prunedByExternalCutoff) {
            val extExact = if (externalPruneMissingExact) null else minExternalExactCutoffApplied
            fold(minExternalCutoffApplied, extExact)
        }
    }

    private fun externalPruneDominatesLocal(): Boolean {
        val local = _incumbentObjective
        val localExact = _exactIncumbentObjective
        val exactExt = minExternalExactCutoffApplied
        return when {
            !prunedByExternalCutoff -> false
            !local.isFinite() && localExact == null -> true
            exactExt != null && localExact != null && exactExt < localExact -> true
            !externalPruneMissingExact && exactExt != null && localExact != null -> false
            else -> minExternalCutoffApplied < local
        }
    }

    @Suppress("LongParameterList")
    private fun weakerExactAtFloor(
        floor: Double,
        treeBound: Double = Double.POSITIVE_INFINITY,
        treeExact: BigFraction? = null,
        includeTree: Boolean = false,
        includeIncumbent: Boolean = false,
        includeUnresolved: Boolean = false,
        includeExternal: Boolean = false,
    ): BigFraction? {
        var found = false
        var best: BigFraction? = null
        fun consider(active: Boolean, bound: Double, exact: BigFraction?) {
            if (!active || bound != floor) return
            if (!found) {
                best = exact
                found = true
            } else {
                best = weakerExactBound(best, exact)
            }
        }
        consider(includeTree, treeBound, treeExact)
        consider(
            includeIncumbent && (_incumbentObjective.isFinite() || _exactIncumbentObjective != null),
            _incumbentObjective,
            _exactIncumbentObjective,
        )
        consider(includeUnresolved && unresolvedLeaves > 0L, unresolvedBound, unresolvedExactBound)
        consider(appliedGapPrune, gapFloor, gapExactFloor)
        consider(boundPruneFloor.isFinite(), boundPruneFloor, boundPruneExactFloor)
        val extExact = if (externalPruneMissingExact) null else minExternalExactCutoffApplied
        consider(includeExternal && prunedByExternalCutoff, minExternalCutoffApplied, extExact)
        return best
    }

    private fun weakerExactBound(a: BigFraction?, b: BigFraction?): BigFraction? =
        if (a == null || b == null) null else if (b < a) b else a
}
