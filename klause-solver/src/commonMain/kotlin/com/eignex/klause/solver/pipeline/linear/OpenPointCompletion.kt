package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

// Pins the columns a source arm found and lets the open theory decide the rest, on one session kept between points.
internal class OpenPointCompletion(
    private val model: Problem,
    private val params: TheoryParams,
    private val preparedSource: PreparedSourcePlan,
    private val lpTuning: LpTuning,
    // What the portfolio of the arm minimizes, which a completed point is certified for.
    private val objective: LinearObjective? = null,
    private val invocation: () -> EngineInvocation?,
) : SourcePointCompletion {
    // Most arms never reach a point, and the query owner projects the whole model when built.
    private var opened: OpenExactNeighborhood? = null

    override val work: Long
        get() = opened?.let { saturatedAdd(it.work, it.preparationWork) } ?: 0L

    override fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion {
        val queries = opened ?: OpenExactNeighborhood(
            model, params, objective, preparedSource, lpTuning, invocation = invocation,
        ).also { opened = it }
        val pins = HashMap<Int, BigFraction>(point.ints.size + point.reals.size)
        for ((id, value) in point.ints) pins[id] = BigFraction.ofInteger(value)
        for ((id, value) in point.reals) pins[model.numIntVars + id] = value
        return when (val result = queries.check(NeighborhoodCondition(point.bools, pins, pins), stop)) {
            is NeighborhoodResult.Witness -> SourceCompletion.Completed(result.sample)
            NeighborhoodResult.Refuted -> SourceCompletion.Withheld
            NeighborhoodResult.Undecided, NeighborhoodResult.Paused ->
                if (stop() && !queries.exhausted) SourceCompletion.Stopped else SourceCompletion.Withheld
        }
    }

    override fun close() {
        opened?.close()
    }
}
