package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.BigFraction
import kotlin.math.ceil
import kotlin.math.floor

@InternalKlauseApi
enum class BnbColumnKind {
    BOOLEAN,
    INTEGER,
    REAL,
}

// A single column bound tightening active on a node and its subtree (integer, Boolean, or real).
@InternalKlauseApi
data class BnbBoundChange(
    val column: Int,
    val upper: Boolean,
    val bound: BigFraction,
    val strict: Boolean = false,
) {
    constructor(column: Int, upper: Boolean, bound: Long, strict: Boolean = false) :
        this(column, upper, BigFraction.ofLong(bound), strict)
}

// A local linear row active on a node and its subtree (e.g. spatial estimator, aggregate split, or local cut).
// When `permanent` is true (requires a globally valid underlying row), the row survives backtracking pops.
@InternalKlauseApi
class BnbLocalRow(
    val row: Any,
    val origin: Any? = null,
    val permanent: Boolean = false,
)

@InternalKlauseApi
data class BnbProbeSide(
    val objective: Double?,
    val infeasible: Boolean,
    val iterations: Int,
)

@InternalKlauseApi
data class BnbProbeResult(
    val down: BnbProbeSide,
    val up: BnbProbeSide,
) {
    val totalIterations: Int get() = down.iterations + up.iterations
}

// Shifts both probe sides by a constant objective offset (e.g. a Boolean or fixed-variable term).
@InternalKlauseApi
fun BnbProbeResult.withObjectiveOffset(offset: Double): BnbProbeResult =
    if (!offset.isFinite() || offset == 0.0) {
        this
    } else {
        BnbProbeResult(
            down = down.copy(objective = down.objective?.plus(offset)),
            up = up.copy(objective = up.objective?.plus(offset)),
        )
    }

@InternalKlauseApi
enum class BnbBranchSource {
    PSEUDOCOST,
    PROBE,
    FALLBACK,
    ADAPTER,
}

@InternalKlauseApi
data class BnbBranchChild(
    val boundChanges: List<BnbBoundChange> = emptyList(),
    val localRows: List<BnbLocalRow> = emptyList(),
    val adapterState: Any? = null,
    val preferred: Boolean = false,
    val branchColumn: Int = -1,
    val branchUpper: Boolean = false,
    val branchFraction: Double = Double.NaN,
    val estimatedBound: Double = Double.NaN,
    val dualBoundCap: Double = Double.POSITIVE_INFINITY,
    val decision: SearchDecision? = null,
)

@InternalKlauseApi
data class BnbBranch(
    val children: List<BnbBranchChild>,
    val source: BnbBranchSource,
    val column: Int = -1,
)

// The children `x[column] <= floorValue` and `x[column] >= floorValue + 1`, in that order. A null `floorValue` is a
// split point outside Long, which only the adapter states can carry. Both children take `fraction` as the distance of
// the branching value above the floor: `PseudocostStore.observe` derives the up distance itself.
@Suppress("LongParameterList")
@InternalKlauseApi
fun integerBranchChildren(
    column: Int,
    floorValue: Long?,
    fraction: Double,
    preferUpper: Boolean,
    downState: Any? = null,
    upState: Any? = null,
    downEstimate: Double = Double.NaN,
    upEstimate: Double = Double.NaN,
    dualBoundCap: Double = Double.POSITIVE_INFINITY,
): List<BnbBranchChild> {
    fun child(upper: Boolean) = BnbBranchChild(
        boundChanges = if (floorValue == null) emptyList()
        else listOf(BnbBoundChange(column, upper, if (upper) floorValue else floorValue + 1L)),
        adapterState = if (upper) downState else upState,
        preferred = upper != preferUpper,
        branchColumn = column,
        branchUpper = upper,
        branchFraction = fraction,
        estimatedBound = if (upper) downEstimate else upEstimate,
        dualBoundCap = dualBoundCap,
    )
    return listOf(child(upper = true), child(upper = false))
}

// One node in the branch-and-bound tree. Stores only incremental bound changes and local linear rows
// relative to `parent`, plus `warmBasis` from the parent's optimal LP for warm-starting.
@InternalKlauseApi
class BnbNode(
    val id: Long,
    val parent: BnbNode?,
    val depth: Int,
    val boundChanges: List<BnbBoundChange>,
    val localRows: List<BnbLocalRow>,
    var dualBound: Double,
    var exactDualBound: BigFraction?,
    val warmBasis: Any?,
    val branchColumn: Int,
    val branchUpper: Boolean,
    val branchFraction: Double,
    val parentLpObjective: Double,
    var estimate: Double,
    val adapterState: Any? = null,
    val dualBoundCap: Double = Double.POSITIVE_INFINITY,
    val ownerSlotId: Int = -1,
    val decision: SearchDecision? = null,
) {
    // Monotonically tighten this node's inherited dual bound from a reprocessed root bound.
    fun raiseDualBound(floor: Double, exactFloor: BigFraction?): Boolean {
        var changed = false
        if (floor.isFinite() && floor > dualBound) {
            dualBound = floor
            if (estimate.isFinite() && estimate < floor) estimate = floor
            changed = true
        }
        if (exactFloor != null && !dualBoundCap.isFinite()) {
            val current = exactDualBound
            if (current == null || exactFloor > current) {
                exactDualBound = exactFloor
                changed = true
            }
        }
        return changed
    }

    // Reconstruct the path from root (index 0) to this node (last element).
    fun pathFromRoot(): List<BnbNode> {
        val result = ArrayList<BnbNode>(depth + 1)
        var cursor: BnbNode? = this
        while (cursor != null) {
            result.add(cursor)
            cursor = cursor.parent
        }
        result.reverse()
        return result
    }

    @InternalKlauseApi
    companion object {
        // The node every path starts from. A search that has solved the root LP states what it found.
        fun root(
            id: Long = 0L,
            ownerSlotId: Int = -1,
            bound: Double = Double.NEGATIVE_INFINITY,
            exactBound: BigFraction? = null,
            basis: Any? = null,
            lpObjective: Double = Double.NEGATIVE_INFINITY,
        ): BnbNode = BnbNode(
            id = id,
            parent = null,
            depth = 0,
            boundChanges = emptyList(),
            localRows = emptyList(),
            dualBound = bound,
            exactDualBound = exactBound,
            warmBasis = basis,
            branchColumn = -1,
            branchUpper = false,
            branchFraction = Double.NaN,
            parentLpObjective = lpObjective,
            estimate = bound,
            ownerSlotId = ownerSlotId,
        )
    }
}

// Populates `pendingSteps` with the nodes strictly below the lowest common ancestor of `currentPath`
// and `target` in bottom-up order (target at index 0), and returns the number of shared prefix nodes
// in `currentPath`. Runs in O(distance to LCA) on canonical-depth trees without allocating.
@Suppress("ReturnCount")
@InternalKlauseApi
fun computePathTransition(
    currentPath: List<BnbNode>,
    target: BnbNode,
    pendingSteps: ArrayList<BnbNode>,
): Int {
    pendingSteps.clear()
    val currentSize = currentPath.size
    if (currentSize == 0) {
        collectToRoot(target, pendingSteps)
        return 0
    }
    val last = currentPath[currentSize - 1]
    if (target === last) return currentSize
    if (target.parent === last) {
        pendingSteps.add(target)
        return currentSize
    }
    if (last.depth == currentSize - 1) {
        val shared = walkUpToSharedPrefix(currentPath, target, pendingSteps)
        if (shared >= 0) return shared
    }
    pendingSteps.clear()
    val targetPath = target.pathFromRoot()
    var shared = 0
    val maxCommon = minOf(currentSize, targetPath.size)
    while (shared < maxCommon && currentPath[shared] === targetPath[shared]) {
        shared++
    }
    for (i in targetPath.lastIndex downTo shared) {
        pendingSteps.add(targetPath[i])
    }
    return shared
}

private fun collectToRoot(target: BnbNode, out: ArrayList<BnbNode>) {
    var cursor: BnbNode? = target
    while (cursor != null) {
        out.add(cursor)
        cursor = cursor.parent
    }
}

private fun BnbNode.hasCanonicalDepth(): Boolean {
    val p = parent
    return if (p == null) depth == 0 else depth == p.depth + 1
}

// Walks from `target` up to its LCA with `currentPath` (assumed canonical depth 0..size-1).
// Returns the shared prefix length, or -1 if a non-canonical depth is encountered.
@Suppress("ReturnCount")
private fun walkUpToSharedPrefix(
    currentPath: List<BnbNode>,
    target: BnbNode,
    pendingSteps: ArrayList<BnbNode>,
): Int {
    val currentSize = currentPath.size
    var cursor: BnbNode? = target
    while (cursor != null && cursor.depth >= currentSize) {
        if (!cursor.hasCanonicalDepth()) return -1
        pendingSteps.add(cursor)
        cursor = cursor.parent
    }
    while (cursor != null) {
        val idx = cursor.depth
        if (idx in 0 until currentSize && currentPath[idx] === cursor) {
            return idx + 1
        }
        if (!cursor.hasCanonicalDepth()) return -1
        pendingSteps.add(cursor)
        cursor = cursor.parent
    }
    return 0
}

@InternalKlauseApi
sealed interface BnbPropagationOutcome {
    @InternalKlauseApi
    data class Consistent(
        val boundChanges: List<BnbBoundChange> = emptyList(),
        val localRows: List<BnbLocalRow> = emptyList(),
        val dualBoundCap: Double = Double.POSITIVE_INFINITY,
    ) : BnbPropagationOutcome

    @InternalKlauseApi
    data class Infeasible(val evidence: Any? = null) : BnbPropagationOutcome

    @InternalKlauseApi
    data object Paused : BnbPropagationOutcome

    @InternalKlauseApi
    data class Indeterminate(val reason: TerminationReason) : BnbPropagationOutcome
}

// How a node ends whose LP edit did not stand, or null when it did.
@InternalKlauseApi
fun Boolean?.lpRejection(stop: ExecutionControl): BnbPropagationOutcome? = when (this) {
    true -> null
    false -> BnbPropagationOutcome.Infeasible()
    null -> BnbPropagationOutcome.Indeterminate(
        if (stop()) TerminationReason.Cancelled else TerminationReason.RepresentationDeclined,
    )
}

// How a check that may refute a node ends it, or null when the node stays open.
@InternalKlauseApi
fun Boolean?.refutationOutcome(stop: ExecutionControl): BnbPropagationOutcome? = when (this) {
    null -> BnbPropagationOutcome.Indeterminate(
        if (stop()) TerminationReason.Cancelled else TerminationReason.RepresentationDeclined,
    )
    true -> BnbPropagationOutcome.Infeasible()
    false -> null
}

// The node LP result of a rejected propagation or row edit.
@InternalKlauseApi
fun BnbPropagationOutcome.toRejectedLp(
    exactCertified: Boolean = false,
    iterations: Int = 0,
): BnbNodeLpResult = if (this is BnbPropagationOutcome.Indeterminate) {
    BnbNodeLpResult.Indeterminate(reason = reason, iterations = iterations)
} else {
    BnbNodeLpResult.Infeasible(exactCertified, iterations = iterations)
}

@InternalKlauseApi
fun Double.isFractional(integralityTolerance: Double): Boolean {
    if (!isFinite()) return false
    val frac = this - floor(this)
    return frac > integralityTolerance && frac < 1.0 - integralityTolerance
}

@InternalKlauseApi
sealed interface BnbNodeLpResult {
    val iterations: Int

    @InternalKlauseApi
    class Optimal(
        val objective: Double,
        val certifiedBound: Double,
        val exactBound: BigFraction?,
        val primal: DoubleArray,
        val duals: DoubleArray,
        val basis: Any?,
        override val iterations: Int,
        val exactEvidence: Any? = null,
        val isFallback: Boolean = false,
    ) : BnbNodeLpResult

    @InternalKlauseApi
    data class Infeasible(
        val exactCertified: Boolean,
        val evidence: Any? = null,
        override val iterations: Int = 0,
    ) : BnbNodeLpResult

    @InternalKlauseApi
    class Unbounded(
        val primal: DoubleArray,
        val direction: DoubleArray,
        override val iterations: Int = 0,
    ) : BnbNodeLpResult

    @InternalKlauseApi
    data class Indeterminate(
        val bound: Double? = null,
        val exactBound: BigFraction? = null,
        val paused: Boolean = false,
        val reason: TerminationReason = TerminationReason.Unsupported,
        override val iterations: Int = 0,
    ) : BnbNodeLpResult
}

@InternalKlauseApi
fun cancelledNodeLp(iterations: Int, paused: Boolean = false) = BnbNodeLpResult.Indeterminate(
    paused = paused,
    reason = TerminationReason.Cancelled,
    iterations = iterations,
)

@InternalKlauseApi
sealed interface BnbIncumbentCheck {
    @InternalKlauseApi
    data class Feasible(
        val objective: Double,
        val exactObjective: BigFraction?,
        val witness: Any,
        val canCloseLeaf: Boolean = false,
        val followUp: BnbIncumbentCheck? = null,
    ) : BnbIncumbentCheck

    @InternalKlauseApi
    data object Infeasible : BnbIncumbentCheck

    @InternalKlauseApi
    data class Unbounded(val witness: Any) : BnbIncumbentCheck

    @InternalKlauseApi
    data class NeedsBranching(val branch: BnbBranch? = null) : BnbIncumbentCheck

    /**
     * Spatial leaf reached its minimum box width or an uncloseable open side without finding a
     * verified witness or refuting the box. Deferring lets sibling nodes continue; if an incumbent
     * later closes [bound], global optimality can still be proved.
     */
    @InternalKlauseApi
    data class UnresolvedLeaf(
        val bound: Double,
        val exactBound: BigFraction? = null,
        val reason: TerminationReason = TerminationReason.RepresentationDeclined,
    ) : BnbIncumbentCheck

    @InternalKlauseApi
    data object Paused : BnbIncumbentCheck

    @InternalKlauseApi
    data class Indeterminate(val reason: TerminationReason) : BnbIncumbentCheck
}

@InternalKlauseApi
enum class BnbBranchingMode {
    RELIABILITY_PSEUDOCOST,
    FIRST_FRACTIONAL,
}

@InternalKlauseApi
data class BnbConfig(
    val branchingMode: BnbBranchingMode = BnbBranchingMode.RELIABILITY_PSEUDOCOST,
    // Strong-branching reliability and probing caps: fixed-node multi-seed MIP A/B across 39 MIPLIB/OR-Lib
    // instances showed 1000 + 0.25 * nonRootLpIterations with 4 reliability observations, 50 pivots/side,
    // 8 candidates, and lookahead 3 outperformed looser budgets (2000 + 0.5) on both proven optima and node
    // throughput. Exceeding the iteration budget, maxProbeCandidates, or probeLookahead non-improving probes
    // stops probing and selects the best candidate scored so far; exceeding maxProbeIterationsPerSide stops that
    // side's probe and uses its stopped dual bound or pseudocost estimate.
    val reliabilityThreshold: Int = 4,
    val initialProbeIterations: Long = 1_000L,
    val probeIterationRatio: Double = 0.25,
    val maxProbeIterationsPerSide: Int = 50,
    val maxProbeCandidates: Int = 8,
    val probeLookahead: Int = 3,
    // Tree exploration limits: exceeding plungeLimit ends a plunge and returns to best-bound selection unless
    // open nodes reach maxOpenNodes, which forces plunging to bound heap growth without dropping nodes.
    val plungeLimit: Int = 16,
    val preIncumbentPlungeLimit: Int = plungeLimit,
    val preserveInitialPlunge: Boolean = false,
    val rootCutRounds: Boolean = true,
    val maxOpenNodes: Int = 1_000_000,
    val integralityTolerance: Double = 0.0,
    val boundPruningTolerance: Double = 0.0,
    val dfsTieBreak: Boolean = false,
    val preemptOnSliceDeadline: Boolean = true,
    val tuning: BnbTuning = BnbTuning.DEFAULT,
)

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

@InternalKlauseApi
sealed interface BnbTerminal {
    @InternalKlauseApi
    data class Optimal(
        val objective: Double,
        val exactObjective: BigFraction?,
        val witness: Any,
        val dualBound: Double,
        val exactDualBound: BigFraction?,
        val gapClosed: Boolean = false,
    ) : BnbTerminal

    @InternalKlauseApi
    data object Infeasible : BnbTerminal

    @InternalKlauseApi
    data class ExhaustedByCutoff(
        val cutoff: Double,
        val dualBound: Double,
        val exactDualBound: BigFraction?,
        val gapClosed: Boolean = false,
        val incumbentObjective: Double? = null,
        val exactIncumbentObjective: BigFraction? = null,
        val incumbentWitness: Any? = null,
    ) : BnbTerminal

    @InternalKlauseApi
    data class Unbounded(val witness: Any) : BnbTerminal

    @InternalKlauseApi
    data class Stopped(
        val reason: TerminationReason,
        val incumbentObjective: Double?,
        val exactIncumbentObjective: BigFraction?,
        val incumbentWitness: Any?,
        val dualBound: Double,
        val exactDualBound: BigFraction?,
    ) : BnbTerminal
}

// The objective bound that closed the tree, positive infinity when it held no point, or null when it is still open.
@InternalKlauseApi
val BnbTerminal.closedBound: Double?
    get() = when (this) {
        is BnbTerminal.Optimal ->
            if (dualBound.isFinite() && (gapClosed || dualBound < objective)) dualBound else objective
        BnbTerminal.Infeasible -> Double.POSITIVE_INFINITY
        is BnbTerminal.ExhaustedByCutoff -> dualBound
        is BnbTerminal.Unbounded, is BnbTerminal.Stopped -> null
    }

@InternalKlauseApi
fun effectiveDualBound(raw: Double, integralObjective: Boolean, tol: Double): Double {
    if (!raw.isFinite()) return raw
    if (!integralObjective) return raw
    val ceiled = ceil(raw - tol)
    return if (ceiled.isFinite()) ceiled else raw
}

// Resolves exact incumbent/bound endpoints for optimality-gap checks across finite, spatial, and linear adapters.
@Suppress("LongParameterList")
@InternalKlauseApi
inline fun closesExactGap(
    incumbent: Double,
    exactIncumbent: BigFraction?,
    bound: Double,
    exactBound: BigFraction?,
    requireExact: Boolean = false,
    check: (incumbent: BigFraction, bound: BigFraction) -> Boolean,
): Boolean {
    val inc = if (requireExact) exactIncumbent else (exactIncumbent ?: BigFraction.ofDouble(incumbent))
    val bnd = if (requireExact) exactBound else (exactBound ?: BigFraction.ofDouble(bound))
    if (inc == null || bnd == null) return false
    return check(inc, bnd)
}

@InternalKlauseApi
interface BnbBranchColumns {
    val numColumns: Int

    fun columnKind(column: Int): BnbColumnKind
    fun columnLower(column: Int): Double
    fun columnUpper(column: Int): Double
}

@InternalKlauseApi
sealed interface BnbNodeAdapter {
    val integralObjective: Boolean

    // Synchronize domain and theory state to the active path.
    fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome

    // Optional extra branching candidates or pre-branching checks (e.g. unassigned Booleans outside LP).
    fun beforeEvaluation(node: BnbNode, stop: ExecutionControl): BnbBranch? = null

    // Build a single tightened child for probe-discovered domain tightenings, updating any
    // adapter-specific node state. Return `null` when the adapter cannot tighten in place and
    // prefers falling back to a normal split.
    fun applyDomainTightenings(node: BnbNode, boundChanges: List<BnbBoundChange>): BnbBranchChild? =
        BnbBranchChild(
            boundChanges = boundChanges,
            adapterState = node.adapterState,
            preferred = true,
            dualBoundCap = node.dualBoundCap,
        )

    // Standing external incumbent cutoff in minimized working units, or +Infinity if none.
    fun externalIncumbentCutoff(): Double = Double.POSITIVE_INFINITY

    // Standing exact external incumbent cutoff in minimized working units, or null if unavailable.
    fun externalIncumbentExactCutoff(): BigFraction? = null

    // Whether a satisfaction-only search can stop immediately once an incumbent witness is accepted.
    fun isSatisfactionComplete(): Boolean = false

    // Notify adapter whenever the engine's persistent global dual bound improves.
    fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {}

    // Notify adapter whenever a strictly better incumbent is accepted.
    fun onIncumbentFound(objective: Double, exactObjective: BigFraction?, witness: Any) {}

    // Whether `bound` closes the configured optimality gap against `incumbent`.
    fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean = false

    // Called when a node is closed (infeasible, bound-pruned, or optimal leaf).
    fun onNodeClosed(node: BnbNode, prunedByBound: Boolean, exactEvidence: Any?) {}

    // Called when a node is split into children.
    fun onNodeSplit(node: BnbNode, branch: BnbBranch, children: List<BnbNode>) {}

    // Whether peer clauses or bounds imported into this adapter may rely on the pool's standing cutoff.
    fun mayDependOnExternalCutoff(): Boolean = false

    // Attach the engine's pseudocost store so adapters performing custom splits (such as spatial
    // continuous branching) can read learned pseudocosts alongside the engine's discrete brancher.
    fun attachPseudocosts(store: PseudocostStore) {}
}

@InternalKlauseApi
interface BnbLpAdapter : BnbNodeAdapter, BnbBranchColumns {
    val numericalMode: Boolean

    // Solve the node LP warm-started from `warm`.
    fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl): BnbNodeLpResult

    // Solve or resume the node LP, pausing cleanly without discarding simplex state when `shouldPause` fires.
    fun solveNodeLp(
        node: BnbNode,
        warm: Any?,
        stop: ExecutionControl,
        shouldPause: () -> Boolean,
    ): BnbNodeLpResult = solveNodeLp(node, warm, stop.includingStop(ExecutionControl { shouldPause() }))

    // Separate cuts at the root through `lp/cut` and re-solve warm-started.
    fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult = initial

    // Separate node-local cuts (e.g. spatial tangent cuts) and re-solve warm-started.
    fun separateNodeCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult = initial

    // Optional reduced-cost fixing using the node's LP result and standing `cutoff`.
    fun applyReducedCostFixing(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbPropagationOutcome = BnbPropagationOutcome.Consistent()

    // Warm-started strong-branching probe of `x[column] <= floorValue` and `x[column] >= floorValue + 1`
    // capped at `iterationLimit` simplex iterations per side. Runs float simplex only in numerical mode.
    fun probeColumn(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? = null

    // Inspect the LP point: run primal heuristics, check integrality/source feasibility, or return an
    // adapter-defined split (e.g., indicator, Boolean, hole, or spatial real split).
    fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck

    // Confirm an unbounded recession ray; return a non-null witness payload if confirmed.
    fun checkUnbounded(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): Any? = null

    // Source-feasible point near the finite end of an unbounded relaxation. It never closes the node.
    fun unboundedIncumbent(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? = null

    // Optional branch (such as OBBT tightening or splitting an open nonlinear coordinate)
    // when the node LP is unbounded and checkUnbounded did not confirm a true source recession.
    fun onUnboundedRelaxation(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? = null

    fun createIntegerChildren(
        node: BnbNode,
        split: BranchSelection.Split,
        objective: Double,
    ): List<BnbBranchChild> = split.children(objective)

    // Fallback branch when no fractional LP integer/Boolean columns exist yet the node cannot be
    // closed by bound (for example, unfixed non-LP CP variables, spatial real boxes, or fallback LPs).
    fun fallbackBranch(node: BnbNode, result: BnbNodeLpResult.Optimal, stop: ExecutionControl): BnbBranch? = null
}
