package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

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

    fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome

    // Optional extra branching candidates or pre-branching checks (e.g. unassigned Booleans outside LP).
    fun beforeEvaluation(node: BnbNode, stop: ExecutionControl): BnbBranch? = null

    // Return null to request a normal split when a probe cannot tighten the adapter state in place.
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

    fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {}

    fun onIncumbentFound(objective: Double, exactObjective: BigFraction?, witness: Any) {}

    fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean = false

    fun onNodeClosed(node: BnbNode, prunedByBound: Boolean, exactEvidence: Any?) {}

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
