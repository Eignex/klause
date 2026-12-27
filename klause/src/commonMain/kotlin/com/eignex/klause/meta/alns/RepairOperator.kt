package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.engine.Optimizer
import com.eignex.klause.engine.RepairSearch
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.util.numbers.saturatedAdd
import kotlin.random.Random

// A null repair could not reach feasibility; ALNS scores it as a rejected iteration.
internal fun interface RepairOperator {
    fun repair(context: RepairContext): Sample?

    companion object {
        val Defaults: List<RepairOperator> = listOf(
            InnerLsRepair(label = "standard"),
            InnerLsRepair(label = "quick", flipsOverride = 200L),
            InnerLsRepair(label = "deep", flipsOverride = 5_000L),
        )
    }
}

// Operators delegating to the inner solver should route through session, when present, so cross-iteration
// state survives.
internal data class RepairContext(
    val inner: Optimizer<LocalSearchParams>,
    val params: LocalSearchParams,
    val objective: Objective,
    val pinAssumptions: Assumptions,
    val incumbent: Sample,
    val freed: FreedVars,
    val rng: Random = Random.Default,
    val session: LocalSearchSession? = null,
    val backtrack: Optimizer<BacktrackParams>? = null,
    val backtrackParams: BacktrackParams? = null,
    // Reuses one session and LP across fragments, so it prunes against the monotone bestObjective cutoff.
    val repairSearch: RepairSearch? = null,
    val bestObjective: Double = Double.POSITIVE_INFINITY,
    val recordInnerWork: ((nodes: Long, moves: Long) -> Unit)? = null,
    // Total CP work units (decisions plus scaled propagation/LP work) spent by a CP repair call.
    val recordInnerCpWork: ((work: Long) -> Unit)? = null,
    val recordRepairResult: ((MinimizeResult) -> Unit)? = null,
    val weightedObjective: WeightedClauseObjective? = null,
    // Value of incumbent when only a caller's score knows it.
    val incumbentScore: Double? = null,
    // Remaining repair decision allowance for the containing slice or node budget.
    val maxRepairDecisions: Long = Long.MAX_VALUE,
) {
    fun evaluate(sample: Sample): Double = weightedObjective?.evaluate(sample) ?: objective.evaluate(sample)
}

internal class InnerLsRepair(val label: String = "standard", val flipsOverride: Long? = null) : RepairOperator {
    override fun repair(context: RepairContext): Sample? {
        val params = if (flipsOverride != null) {
            context.params.copy(maxFlips = minOf(flipsOverride, context.params.maxFlips))
        } else {
            context.params
        }
        val merged = params.withAssumptions(context.pinAssumptions)
        // The session carries weight learning and activity recency across iterations.
        val result = context.session?.minimize(context.objective, merged)
            ?: context.inner.minimize(context.objective, merged)
        context.recordInnerWork?.invoke(
            result.stats.search.nodes.sum.toLong(), result.stats.ls.moves.sum.toLong(),
        )
        context.recordRepairResult?.invoke(result)
        return result.assignment
    }

    override fun toString(): String = "InnerLsRepair($label${flipsOverride?.let { ", flips=$it" }.orEmpty()})"
}

// A bounded branch-and-bound over the freed neighbourhood under the pinned complement, pruning against the
// incumbent objective so a hopeless fragment is abandoned early and only a strictly improving completion returns.
internal class BacktrackRepair(val label: String = "standard", val maxDecisions: Long = 2_000L) : RepairOperator {
    override fun repair(context: RepairContext): Sample? {
        val decisionBudget = minOf(maxDecisions, context.maxRepairDecisions)
        // The reused session's accumulated objective bounds only tighten, so it needs the monotone cutoff.
        context.repairSearch?.let {
            val record = context.recordInnerWork
            val recordCpWork = context.recordInnerCpWork
            val before = if (record != null) it.stats.search.nodes.sum.toLong() else 0L
            val workBefore = if (recordCpWork != null) it.work else 0L
            val step = it.repairStep(
                context.pinAssumptions, decisionBudget, context.bestObjective, context.params.cancellation,
            )
            record?.invoke(it.stats.search.nodes.sum.toLong() - before, 0L)
            recordCpWork?.invoke((it.work - workBefore).coerceAtLeast(0L))
            context.recordRepairResult?.invoke(step.sample?.let { sample ->
                MinimizeResult.BestFound(sample, context.evaluate(sample),
                    checkNotNull(step.reason), it.stats)
            } ?: MinimizeResult.Unknown(checkNotNull(step.reason), it.stats))
            return step.sample
        }
        val engine = context.backtrack ?: return null
        val base = context.backtrackParams ?: return null
        val incumbentObjective = context.incumbentScore
            ?: context.bestObjective.takeIf { it.isFinite() }
            ?: context.evaluate(context.incumbent)
        val pinned = base
            .withAssumptions(context.pinAssumptions)
            .copy(
                maxDecisions = decisionBudget,
                objectiveBoundSupplier = { incumbentObjective },
                sharedIncumbents = null,
                cancellation = base.cancellation or context.params.cancellation,
            )
        val result = engine.minimize(context.objective, pinned)
        val nodes = result.stats.search.nodes.sum.toLong()
        val propWork = result.stats.search.propagationWork.sum.toLong() / PROPAGATION_WORK_PER_NODE
        context.recordInnerWork?.invoke(nodes, result.stats.ls.moves.sum.toLong())
        context.recordInnerCpWork?.invoke(saturatedAdd(nodes, propWork))
        context.recordRepairResult?.invoke(result)
        return result.assignment
    }

    override fun toString(): String = "BacktrackRepair($label, maxDecisions=$maxDecisions)"

    companion object {
        val Defaults: List<RepairOperator> = listOf(
            BacktrackRepair(label = "quick", maxDecisions = 500L),
            BacktrackRepair(label = "standard", maxDecisions = 2_000L),
            BacktrackRepair(label = "deep", maxDecisions = 10_000L),
        )
    }
}
