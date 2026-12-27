package com.eignex.klause.bnb

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// A relaxation may refute the node or contribute a bound without deciding its source feasibility.
// The engine consults the point only after pruning and importing root deductions.
internal sealed interface BnbNodeEvaluation {
    class Refuted(val evidence: Any? = null) : BnbNodeEvaluation
    class Stopped(val reason: TerminationReason) : BnbNodeEvaluation
    class Paused(val reason: TerminationReason = TerminationReason.Cancelled) : BnbNodeEvaluation
}

internal interface BnbNodePoint : BnbNodeEvaluation {
    val objective: Double
    val certifiedBound: Double
    val exactBound: BigFraction? get() = null
    val exactEvidence: Any? get() = null

    // A guide orders exhaustive alternatives. It is never a certificate for a bound or a witness.
    val guideSize: Int get() = 0
    fun guideValue(column: Int): Double = Double.NaN
    fun check(node: BnbNode, stop: ExecutionControl): BnbIncumbentCheck

    fun split(node: BnbNode, selection: BranchSelection.Split): List<BnbBranchChild> = emptyList()
    fun fallback(node: BnbNode, stop: ExecutionControl): BnbBranch? = null
}

internal val BnbNodePoint.warmBasis get() = (this as? BnbLpPoint)?.result?.basis
internal val BnbNodePoint.isFallback get() = this is BnbLpPoint && result.isFallback

internal interface BnbTheoryAdapter : BnbNodeAdapter {
    fun evaluateNode(node: BnbNode, stop: ExecutionControl, shouldPause: (() -> Boolean)?): BnbNodeEvaluation
}

internal class BnbLpRay(val adapter: BnbLpAdapter, val result: BnbNodeLpResult.Unbounded) : BnbNodeEvaluation

internal class BnbLpPoint(
    val adapter: BnbLpAdapter,
    val result: BnbNodeLpResult.Optimal,
) : BnbNodePoint {
    override val objective get() = result.objective
    override val certifiedBound get() = result.certifiedBound
    override val exactBound get() = result.exactBound
    override val exactEvidence get() = result.exactEvidence
    override val guideSize get() = if (result.isFallback) 0 else result.primal.size
    override fun guideValue(column: Int) = result.primal[column]

    override fun check(node: BnbNode, stop: ExecutionControl) = adapter.checkPrimalPoint(node, result, stop)

    override fun split(node: BnbNode, selection: BranchSelection.Split) = adapter.createIntegerChildren(
        node, selection.column, selection.value, selection.floorValue, result,
        objective + selection.downGain, objective + selection.upGain, selection.upGain < selection.downGain,
    )

    override fun fallback(node: BnbNode, stop: ExecutionControl) = adapter.fallbackBranch(node, result, stop)
}

internal fun BnbLpAdapter.evaluation(result: BnbNodeLpResult): BnbNodeEvaluation = when (result) {
    is BnbNodeLpResult.Infeasible -> BnbNodeEvaluation.Refuted(result.evidence)
    is BnbNodeLpResult.Indeterminate -> if (result.paused) BnbNodeEvaluation.Paused(result.reason)
    else BnbNodeEvaluation.Stopped(result.reason)
    is BnbNodeLpResult.Unbounded -> BnbLpRay(this, result)
    is BnbNodeLpResult.Optimal -> BnbLpPoint(this, result)
}
