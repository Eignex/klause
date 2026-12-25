package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.math.ceil

internal class TheoryCompletion(
    private val model: Problem,
    params: TheoryParams,
    preparedSource: PreparedSourcePlan? = null,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) : CandidateCompletion, AutoCloseable {
    private val adapter = OpenExactNeighborhood(
        model, params, preparedSource = preparedSource, lpEngineTuning = lpEngineTuning,
    )
    val stats: SolveStats get() = adapter.stats
    val declined: Boolean get() = adapter.declined

    override fun complete(candidate: Sample, cancellation: ExecutionControl): Completion {
        require(candidate.numBoolVars == model.numBoolVars && candidate.numIntVars == model.numIntVars) {
            "completion requires the source discrete coordinates"
        }
        val pins = (0 until model.numBoolVars).associateWith(candidate::boolValue)
        val integers = (0 until model.numIntVars).associateWith {
            BigFraction.of(candidate.exactIntValue(it), BIG_ONE)
        }
        val before = adapter.work
        val result = adapter.check(ExactNeighborhoodCondition(pins, integers, integers), cancellation)
        val work = ceil((adapter.work - before).coerceAtLeast(0) * LS_INSTRUCTIONS_PER_WORK).toLong().coerceAtLeast(1L)
        return when (result) {
            is ExactNeighborhoodResult.Witness -> Completion.Witness(result.sample, work)
            ExactNeighborhoodResult.Refuted -> Completion.Refuted(work = work)
            ExactNeighborhoodResult.Undecided, ExactNeighborhoodResult.Paused -> Completion.Undecided(work)
        }
    }

    override fun close() = adapter.close()

    companion object {
        // An exact witness value as the theory prints it: an integer or `numerator/denominator`.
        fun parseRational(text: String): BigFraction {
            val parts = text.split('/')
            val numerator = parseBigInt(parts[0])
            val denominator = if (parts.size > 1) parseBigInt(parts[1]) else BIG_ONE
            return BigFraction.of(numerator, denominator)
        }
    }
}
