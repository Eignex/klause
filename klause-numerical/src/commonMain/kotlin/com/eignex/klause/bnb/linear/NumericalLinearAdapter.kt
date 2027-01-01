package com.eignex.klause.bnb.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.bnb.BnbBranch
import com.eignex.klause.bnb.BnbBranchChild
import com.eignex.klause.bnb.BnbBranchSource
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbIncumbentCheck
import com.eignex.klause.bnb.BnbLpAdapter
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbProbeResult
import com.eignex.klause.bnb.BnbPropagationOutcome
import com.eignex.klause.bnb.BranchSelection
import com.eignex.klause.bnb.closesExactGap
import com.eignex.klause.bnb.refutationOutcome
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.lp.bnb.BnbNodeCutSchedule
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// Presents a `NumericalLinearSearch` to `com.eignex.klause.bnb.BnbEngine`. The engine owns the open nodes, the
// global dual bound and the branching heuristics; a node's state here is the source condition of its path.
@Suppress("TooManyFunctions")
@InternalKlauseApi
class NumericalLinearAdapter(
    private val search: NumericalLinearSearch,
    private val cancellation: ExecutionControl,
    private val onNodeCheck: () -> Boolean = { true },
) : BnbLpAdapter, AutoCloseable {
    private val source = search.source.context
    private val booleans = source.coordinates.asSequence()
        .filter { it.kind == SourceCoordinate.Kind.Boolean }.map { it.id }.sorted().toList().toIntArray()
    private val nodeCutSchedule = BnbNodeCutSchedule(search.bnbTuning)
    private var activeCondition: SourceCondition = source.scope.condition
    private var pending = 1L
    private var peakPending = 1L
    private var retained = 1L
    private var checks = 0L
    private var splits = 0L
    private var closedLeaves = 0L

    val pendingLeaves: Long get() = pending

    fun clearPendingLeaves() {
        pending = 0L
    }

    fun observations(): Map<String, Long> = mapOf(
        "numericalChecks" to checks,
        "numericalFractionalSplits" to splits,
        "numericalClosedLeaves" to closedLeaves,
        "numericalPendingLeaves" to pending,
        "numericalPeakPendingLeaves" to peakPending,
        "numericalRetainedNodes" to retained,
        "numericalLpPreparations" to search.preparations,
        "numericalLpReuses" to search.reuses,
    )

    override val numColumns: Int get() = search.numColumns
    override val integralObjective: Boolean get() = false
    override val numericalMode: Boolean get() = true

    override fun columnKind(column: Int): BnbColumnKind = search.columnKind(column)
    override fun columnLower(column: Int): Double = search.columnBound(activeCondition, column, upper = false)
    override fun columnUpper(column: Int): Double = search.columnBound(activeCondition, column, upper = true)

    private fun conditionOf(node: BnbNode): SourceCondition =
        node.adapterState as? SourceCondition ?: source.scope.condition

    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop() || cancellation()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (search.budget.funding?.exhausted == true) return BnbPropagationOutcome.Paused
        val condition = conditionOf(node)
        activeCondition = condition
        search.rejectsBooleanPrefix(condition, stop).refutationOutcome(stop)?.let { return it }
        if (booleans.all { condition.bools.containsKey(it) }) {
            search.isBoxEmpty(condition, stop).refutationOutcome(stop)?.let { return it }
        }
        return BnbPropagationOutcome.Consistent()
    }

    override fun beforeEvaluation(node: BnbNode, stop: ExecutionControl): BnbBranch? {
        val condition = conditionOf(node)
        val open = booleans.firstOrNull { !condition.bools.containsKey(it) } ?: return null
        fun child(value: Boolean) = BnbBranchChild(
            adapterState = condition.pin(open, value),
            preferred = !value,
            branchColumn = open,
            branchUpper = !value,
        )
        return BnbBranch(listOf(child(false), child(true)), BnbBranchSource.ADAPTER, open)
    }

    override fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl): BnbNodeLpResult {
        if (!onNodeCheck()) return BnbNodeLpResult.Indeterminate(reason = TerminationReason.BudgetExhausted)
        checks++
        return search.solveNodeForBnb(conditionOf(node), warm as? Basis, stop)
    }

    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult = search.separateRootCutsForBnb(initial, stop)

    override fun separateNodeCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult = if (nodeCutSchedule.shouldSeparate(node.depth)) {
        search.separateNodeCutsForBnb(initial, search.bnbTuning.nodeCutMaxCuts, stop)
    } else {
        initial
    }

    override fun probeColumn(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? = search.probeColumnForBnb(result, column, floorValue, iterationLimit, stop)

    override fun applyReducedCostFixing(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbPropagationOutcome {
        val outcome = search.applyReducedCostFixingForBnb(result, cutoff, stop)
        if (outcome is BnbPropagationOutcome.Consistent && outcome.boundChanges.isNotEmpty()) {
            activeCondition = tightened(outcome.boundChanges)
        }
        return outcome
    }

    override fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck = search.checkPrimalForBnb(node.depth, activeCondition, result, stop)

    override fun checkUnbounded(node: BnbNode, result: BnbNodeLpResult.Unbounded, stop: ExecutionControl): Any? =
        search.confirmUnboundedForBnb(conditionOf(node), result, stop)?.also { clearPendingLeaves() }

    override fun onUnboundedRelaxation(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? = search.splitUnboundedForBnb(conditionOf(node), result, stop)?.also { splits++ }

    override fun createIntegerChildren(
        node: BnbNode,
        split: BranchSelection.Split,
        objective: Double,
    ): List<BnbBranchChild> {
        val coordinate = search.coordinateForColumn(split.column)
        splits++
        return split.children(
            objective,
            activeCondition.bound(coordinate, BigFraction.ofLong(split.floorValue), upper = true),
            activeCondition.bound(coordinate, BigFraction.ofLong(split.floorValue + 1L), upper = false),
        )
    }

    override fun onNodeSplit(node: BnbNode, branch: BnbBranch, children: List<BnbNode>) {
        if (children.isEmpty()) return
        pending += children.size - 1L
        retained += children.size.toLong()
        peakPending = maxOf(peakPending, pending)
    }

    override fun onNodeClosed(node: BnbNode, prunedByBound: Boolean, exactEvidence: Any?) {
        if (prunedByBound) {
            val context = exactEvidence as? NumericalLinearSearch.NodeLpContext
            search.recordBoundClosure(
                context?.exactBound ?: node.exactDualBound ?: BigFraction.ofDouble(node.dualBound),
            )
        }
        pending--
        closedLeaves++
    }

    override fun applyDomainTightenings(node: BnbNode, boundChanges: List<BnbBoundChange>): BnbBranchChild =
        BnbBranchChild(
            boundChanges = boundChanges,
            adapterState = tightened(boundChanges),
            preferred = true,
            dualBoundCap = node.dualBoundCap,
        )

    private fun tightened(changes: List<BnbBoundChange>): SourceCondition =
        changes.fold(activeCondition) { condition, change ->
            condition.bound(search.coordinateForColumn(change.column), change.bound, upper = change.upper)
        }

    override fun externalIncumbentCutoff(): Double = search.best?.value?.toDouble() ?: Double.POSITIVE_INFINITY

    override fun externalIncumbentExactCutoff(): BigFraction? = search.best?.value

    override fun isSatisfactionComplete(): Boolean {
        if (!search.satisfactionComplete) return false
        clearPendingLeaves()
        return true
    }

    override fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean = closesExactGap(incumbent, exactIncumbent, bound, exactBound, check = search::closesGap)

    override fun close() = search.close()
}
