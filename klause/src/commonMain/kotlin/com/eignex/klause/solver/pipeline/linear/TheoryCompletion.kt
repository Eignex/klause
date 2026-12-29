package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.ceil

internal class TheoryCompletion(
    private val model: Problem,
    params: TheoryParams,
    preparedSource: PreparedSourcePlan? = null,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    private val sourceCondition: SourceCondition? = null,
    private val wideIntPins: Map<Int, BigFraction> = emptyMap(),
) : CandidateCompletion, AutoCloseable {
    private val adapter = OpenExactNeighborhood(
        model, params, preparedSource = preparedSource, lpTuning = lpTuning,
    )
    val stats: SolveStats get() = adapter.stats
    val declined: Boolean get() = adapter.declined

    override fun complete(candidate: Sample, cancellation: ExecutionControl): Completion {
        require(candidate.numBoolVars == model.numBoolVars && candidate.numIntVars == model.numIntVars) {
            "completion requires the source discrete coordinates"
        }
        val pins = (0 until model.numBoolVars).associateWith(candidate::boolValue)
        val lower = mutableMapOf<Int, BigFraction>()
        val upper = mutableMapOf<Int, BigFraction>()
        for (id in 0 until model.numIntVars) {
            val value = wideIntPins[id] ?: BigFraction.ofInteger(candidate.exactIntValue(id))
            lower[id] = value
            upper[id] = value
        }
        if (sourceCondition != null) {
            for ((id, expected) in sourceCondition.bools) {
                if (id in pins && pins[id] != expected) return Completion.Refuted(work = 1L)
            }
            var conflict = false
            sourceCondition.forEachNumericBound { coordinate, bound, isUpper ->
                val index = when (coordinate.kind) {
                    SourceCoordinate.Kind.Integer -> coordinate.id
                    SourceCoordinate.Kind.Real -> model.numIntVars + coordinate.id
                    SourceCoordinate.Kind.Boolean -> return@forEachNumericBound
                }
                if (isUpper) {
                    val existing = upper[index]
                    if (existing == null || bound < existing) upper[index] = bound
                } else {
                    val existing = lower[index]
                    if (existing == null || bound > existing) lower[index] = bound
                }
                val lo = lower[index]
                val hi = upper[index]
                if (lo != null && hi != null && lo > hi) conflict = true
            }
            if (conflict) return Completion.Refuted(work = 1L)
        }
        val before = adapter.work
        val result = adapter.check(ExactNeighborhoodCondition(pins, lower, upper), cancellation)
        val work = ceil((adapter.work - before).coerceAtLeast(0) * LS_INSTRUCTIONS_PER_WORK).toLong().coerceAtLeast(1L)
        return when (result) {
            is ExactNeighborhoodResult.Witness -> {
                val sample = if (wideIntPins.isEmpty()) {
                    result.sample
                } else {
                    candidate.copy(reals = result.sample.reals).also { it.completedSourceWitness = result.sample }
                }
                Completion.Witness(sample, work)
            }
            ExactNeighborhoodResult.Refuted -> Completion.Refuted(work = work)
            ExactNeighborhoodResult.Undecided, ExactNeighborhoodResult.Paused -> Completion.Undecided(work)
        }
    }

    override fun close() = adapter.close()
}
