package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSession
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.Optimizer
import com.eignex.klause.solver.RepairSearch
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScore
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.result.MinimizeResult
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
    val recordRepairResult: ((MinimizeResult) -> Unit)? = null,
    val weightedObjective: WeightedClauseObjective? = null,
    // Value of incumbent when only a caller's score knows it.
    val incumbentScore: ObjectiveScore? = null,
) {
    fun evaluate(sample: Sample): Double = weightedObjective?.evaluate(sample) ?: objective.evaluate(sample)
}

internal class InnerLsRepair(val label: String = "standard", val flipsOverride: Long? = null) : RepairOperator {
    override fun repair(context: RepairContext): Sample? {
        val params = if (flipsOverride != null) context.params.copy(maxFlips = flipsOverride) else context.params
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
        // The reused session's accumulated objective bounds only tighten, so it needs the monotone cutoff.
        context.repairSearch?.let {
            val record = context.recordInnerWork
            val before = if (record != null) it.stats.search.nodes.sum.toLong() else 0L
            val step = it.repairStep(
                context.pinAssumptions, maxDecisions, context.bestObjective, context.params.cancellation,
            )
            record?.invoke(it.stats.search.nodes.sum.toLong() - before, 0L)
            context.recordRepairResult?.invoke(step.sample?.let { sample ->
                MinimizeResult.BestFound(sample, context.evaluate(sample),
                    checkNotNull(step.reason), it.stats)
            } ?: MinimizeResult.Unknown(checkNotNull(step.reason), it.stats))
            return step.sample
        }
        val engine = context.backtrack ?: return null
        val base = context.backtrackParams ?: return null
        val incumbent = context.incumbentScore ?: ObjectiveScore.binary64(context.evaluate(context.incumbent))
        val cutoff = incumbent.upperValue
        // The cutoff rounds an exact score up, and the incumbent beside it carries the score itself.
        val held = incumbent.exact?.let { VerifiedIncumbent(context.incumbent, it, version = 1L) }
        val pinned = base
            .withAssumptions(context.pinAssumptions)
            .copy(
                maxDecisions = maxDecisions,
                objectiveBoundSupplier = { cutoff },
                sharedIncumbents = held?.let { IncumbentSource { it } },
                cancellation = base.cancellation or context.params.cancellation,
            )
        val result = engine.minimize(context.objective, pinned)
        context.recordInnerWork?.invoke(
            result.stats.search.nodes.sum.toLong(), result.stats.ls.moves.sum.toLong(),
        )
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
