package com.eignex.klause.localsearch

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.localsearch.scoring.MoveScoring
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.util.collections.IntArrayList

internal fun LocalSearchState.scoreCandidate(
    sink: MoveSink,
    index: Int,
    scoring: MoveScoring,
    useFeasibleObjective: Boolean,
): Double {
    if (index >= sink.primitiveCount) {
        val move = sink.compoundAt(index)
        if (useFeasibleObjective) return feasibleObjectiveDelta(shaping.objective, move)
        return when (scoring) {
            MoveScoring.Break -> shapedBreakScore(move)
            MoveScoring.Weighted -> repairNetDelta(move, weighted = true) + feasibleShapedObjective(move)
            MoveScoring.Raw -> repairNetDelta(move, weighted = false) + feasibleShapedObjective(move)
        }
    }
    if (useFeasibleObjective) return feasibleObjectiveDeltaAt(shaping.objective, sink, index)
    return when (scoring) {
        MoveScoring.Break -> shapedBreakScoreAt(sink, index)
        MoveScoring.Weighted -> repairNetDeltaAt(sink, index, weighted = true) + feasibleShapedObjectiveAt(sink, index)
        MoveScoring.Raw -> repairNetDeltaAt(sink, index, weighted = false) + feasibleShapedObjectiveAt(sink, index)
    }
}

private fun LocalSearchState.feasibleShapedObjective(move: Move): Double =
    if (cost == 0L) shapedObjectiveDelta(move) else 0.0

private fun LocalSearchState.feasibleShapedObjectiveAt(sink: MoveSink, index: Int): Double =
    if (cost == 0L) shapedObjectiveDeltaAt(sink, index) else 0.0

internal fun LocalSearchState.breakScoreAt(sink: MoveSink, index: Int): Int {
    if (feedsDefinitionsAt(sink, index)) return evaluateMove(sink.moveAt(index)).breakScore
    return when {
        sink.isIntSetAt(index) -> {
            var count = 0
            forEachIntFactorDelta(sink.varIdAt(index), sink.intValueAt(index)) { _, d -> if (d > 0) count++ }
            count
        }
        sink.isRealSetAt(index) -> {
            var count = 0
            forEachRealFactorDelta(sink.varIdAt(index), sink.realValueAt(index)) { _, d -> if (d > 0) count++ }
            count
        }
        else -> boolBreakCount[sink.varIdAt(index)]
    }
}

internal fun LocalSearchState.shapedBreakScoreAt(sink: MoveSink, index: Int): Double =
    breakScoreAt(sink, index).toDouble() + shapedObjectiveDeltaAt(sink, index)

internal fun LocalSearchState.shapedObjectiveDeltaAt(sink: MoveSink, index: Int): Double {
    val obj = shaping.objective ?: return 0.0
    val lambda = shaping.shapingLambda
    if (lambda == 0.0 || (obj !is LinearObjective && obj !is IncrementalObjective)) return 0.0
    return lambda * checkNotNull(objectiveDeltaAt(obj, sink, index))
}

internal fun LocalSearchState.objectiveDeltaAt(obj: Objective, sink: MoveSink, index: Int): Double? {
    check(!probe.active && !moveActive) { "local-search scoring cannot be nested in a move" }
    val scored = scoringView(obj)
    if (feedsDefinitionsAt(sink, index)) return evaluateMove(sink.moveAt(index), scored).objectiveDelta
    return when (scored) {
        is LinearObjective -> when {
            sink.isIntSetAt(index) -> probe.linearObjectiveDeltaInt(sink.varIdAt(index), sink.intValueAt(index), scored)
            sink.isRealSetAt(index) ->
                probe.linearObjectiveDeltaReal(sink.varIdAt(index), sink.realValueAt(index), scored)
            else -> probe.linearObjectiveDeltaBool(sink.varIdAt(index), scored)
        }
        is WeightedClauseScoring ->
            if (sink.isBoolFlipAt(index)) scored.deltaBoolFlip(assignment, sink.varIdAt(index), ::checkScoringWork)
            else 0.0
        is FunctionalObjective -> {
            val indexed = booleanDelta.takeIf { booleanDeltaOf === scored }
            if (indexed != null) {
                val delta = if (sink.isBoolFlipAt(index)) {
                    indexed.deltaBoolFlip(assignment, sink.varIdAt(index), ::checkScoringWork)
                } else {
                    checkScoringWork()
                    0.0
                }
                phaseTimer?.recordObjectiveScoring("indexed")
                delta
            } else {
                scored.deltaIfApplied(assignment, sink.moveAt(index)).also {
                    phaseTimer?.recordObjectiveScoring("generic")
                }
            }
        }
        is IncrementalObjective -> scored.deltaIfApplied(assignment, sink.moveAt(index))
        else -> null
    }
}

internal fun LocalSearchState.feasibleObjectiveDeltaAt(obj: Objective?, sink: MoveSink, index: Int): Double {
    if (feedsDefinitionsAt(sink, index) && (obj is LinearObjective || obj is FunctionalObjective)) {
        return evaluateMove(sink.moveAt(index), scoringView(obj), feasibleObjective = true).objectiveDelta
    }
    if (netDeltaAt(sink, index) > 0L) return Double.POSITIVE_INFINITY
    return obj?.let { objectiveDeltaAt(it, sink, index) } ?: 0.0
}

internal fun LocalSearchState.netDeltaAt(sink: MoveSink, index: Int): Long {
    if (feedsDefinitionsAt(sink, index)) return evaluateMove(sink.moveAt(index)).netDelta
    return when {
        sink.isIntSetAt(index) -> {
            var sum = 0L
            forEachIntFactorDelta(sink.varIdAt(index), sink.intValueAt(index)) { _, d -> sum += d }
            sum
        }
        sink.isRealSetAt(index) -> {
            var sum = 0L
            forEachRealFactorDelta(sink.varIdAt(index), sink.realValueAt(index)) { _, d -> sum += d }
            sum
        }
        else -> {
            var sum = 0L
            forEachBoolFactorDelta(sink.varIdAt(index)) { _, d -> sum += d }
            sum
        }
    }
}

internal fun LocalSearchState.weightedNetDeltaAt(sink: MoveSink, index: Int): Double {
    val w = weights.factorWeights
    if (feedsDefinitionsAt(sink, index)) return evaluateMove(sink.moveAt(index)).weightedNetDelta
    return when {
        sink.isIntSetAt(index) -> {
            var sum = 0.0
            forEachIntFactorDelta(sink.varIdAt(index), sink.intValueAt(index)) { fid, d ->
                if (d != 0) sum += w[fid] * d
            }
            sum
        }
        sink.isRealSetAt(index) -> {
            var sum = 0.0
            forEachRealFactorDelta(sink.varIdAt(index), sink.realValueAt(index)) { fid, d ->
                if (d != 0) sum += w[fid] * d
            }
            sum
        }
        else -> {
            var sum = 0.0
            forEachBoolFactorDelta(sink.varIdAt(index)) { fid, d -> if (d != 0) sum += w[fid] * d }
            sum
        }
    }
}

internal fun LocalSearchState.repairNetDeltaAt(sink: MoveSink, index: Int, weighted: Boolean): Double {
    if (cost == 0L || !probe.hasCumulativeFactors) {
        return if (weighted) weightedNetDeltaAt(sink, index) else netDeltaAt(sink, index).toDouble()
    }
    if (canScoreWithoutCumulativeProbeAt(sink, index)) {
        return if (weighted && weights.allocated) {
            weightedNetDeltaAt(sink, index)
        } else {
            netDeltaAt(sink, index).toDouble()
        }
    }
    val result = evaluateMove(sink.moveAt(index), refineCumulative = true, weightedResidual = weighted)
    val primary = if (weighted) result.weightedNetDelta else result.netDelta.toDouble()
    return primary + result.cumulativeDelta
}

private fun LocalSearchState.canScoreWithoutCumulativeProbeAt(sink: MoveSink, index: Int): Boolean {
    if (feedsDefinitionsAt(sink, index)) return false
    val occurrences = when {
        sink.isIntSetAt(index) -> projection.intOccurrences[sink.varIdAt(index)]
        sink.isRealSetAt(index) -> projection.realOccurrences[sink.varIdAt(index)]
        else -> projection.boolOccurrences[sink.varIdAt(index)]
    }
    return occurrences.none { problem.factors[it] is Cumulative }
}

internal fun LocalSearchState.confChangedAt(sink: MoveSink, index: Int): Boolean {
    if (index >= sink.primitiveCount) return confChanged(sink.compoundAt(index))
    return when {
        sink.isIntSetAt(index) -> intConfChange[sink.varIdAt(index)]
        sink.isRealSetAt(index) -> true
        else -> boolConfChange[sink.varIdAt(index)]
    }
}

private fun LocalSearchState.confChanged(move: Move): Boolean = when (move) {
    is Move.BoolFlip -> boolConfChange[move.varId]
    is Move.IntSet -> intConfChange[move.varId]
    is Move.RealSet -> true
    is Move.Compound -> move.parts.all { confChanged(it) }
}

internal fun TabuFilter.filterSink(
    state: LocalSearchState,
    sink: MoveSink,
    input: IntArrayList,
    output: IntArrayList,
) {
    output.clear()
    val effective = effectiveTenure(state)
    if (effective <= 0 || input.size == 0) {
        for (i in 0 until input.size) output.add(input[i])
        return
    }
    var anyTabu = false
    for (i in 0 until input.size) {
        if (state.tabu.isTabooAt(sink, input[i], effective)) {
            anyTabu = true
            break
        }
    }
    if (!anyTabu) {
        for (i in 0 until input.size) output.add(input[i])
        return
    }
    for (i in 0 until input.size) {
        val idx = input[i]
        val isTabu = state.tabu.isTabooAt(sink, idx, effective)
        if (!isTabu || aspiration.admitsTabuAt(state, sink, idx)) output.add(idx)
    }
    if (output.size == 0) {
        for (i in 0 until input.size) output.add(input[i])
    }
}

internal fun AspirationCriterion.admitsTabuAt(state: LocalSearchState, sink: MoveSink, index: Int): Boolean {
    if (index >= sink.primitiveCount) return admitsTabu(state, sink.compoundAt(index))
    return when (this) {
        AspirationCriterion.AllowAllWhenAllTabu -> false
        AspirationCriterion.OrImproving -> {
            val delta = state.netDeltaAt(sink, index)
            if (delta < 0L) true
            else if (state.cost != 0L || delta != 0L) false
            else {
                val objective = state.shaping.objective ?: return false
                (state.objectiveDeltaAt(objective, sink, index) ?: 0.0) < 0.0
            }
        }
        AspirationCriterion.OrImprovesBestEver -> state.cost + state.netDeltaAt(sink, index) < state.bestCostSeen
        is AspirationCriterion.Probabilistic -> state.rng.nextDouble() < rate
        is AspirationCriterion.Cooling -> admitsTabuPrimitive(state)
    }
}
