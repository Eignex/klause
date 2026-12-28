package com.eignex.klause.localsearch

import com.eignex.klause.localsearch.scoring.MoveScoring
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.util.collections.IntArrayList

// A scored move is the key and operand its sink packs it into. `move` is its object when the caller holds one, and
// always for a compound; a primitive in a sink has none, so scoring allocates it only for a probe.

internal fun LocalSearchState.scoreCandidate(
    sink: MoveSink,
    index: Int,
    scoring: MoveScoring,
    useFeasibleObjective: Boolean,
): Double {
    val key = sink.keyAt(index)
    val operand = sink.operandAt(index)
    val compound = sink.compoundOrNullAt(index)
    if (useFeasibleObjective) return feasibleObjectiveDelta(shaping.objective, key, operand, compound)
    if (scoring == MoveScoring.Break) return shapedBreakScore(key, operand, compound)
    val repair = repairNetDelta(key, operand, compound, weighted = scoring == MoveScoring.Weighted)
    return repair + if (cost == 0L) shapedObjectiveDelta(key, operand, compound) else 0.0
}

private fun moveOf(key: Long, operand: Long, move: Move?): Move = move ?: MoveSink.decode(key, operand)

// Only a probe sees how the parts of a compound interact or what a definition input propagates.
private fun LocalSearchState.needsProbe(key: Long): Boolean = MoveSink.isCompound(key) || feedsDefinitions(key, null)

internal fun LocalSearchState.breakScore(key: Long, operand: Long, move: Move?): Int {
    if (needsProbe(key)) return evaluateMove(moveOf(key, operand, move)).breakScore
    if (MoveSink.isBoolFlip(key)) return boolBreakCount[MoveSink.varOf(key)]
    var count = 0
    forEachFactorDelta(key, operand) { _, d -> if (d > 0) count++ }
    return count
}

internal fun LocalSearchState.shapedBreakScore(key: Long, operand: Long, move: Move?): Double =
    breakScore(key, operand, move).toDouble() + shapedObjectiveDelta(key, operand, move)

internal fun LocalSearchState.shapedObjectiveDelta(key: Long, operand: Long, move: Move?): Double {
    val obj = shaping.objective ?: return 0.0
    val lambda = shaping.shapingLambda
    if (lambda == 0.0 || (obj !is LinearObjective && obj !is IncrementalObjective)) return 0.0
    return lambda * checkNotNull(objectiveDelta(obj, key, operand, move))
}

internal fun LocalSearchState.objectiveDelta(obj: Objective, key: Long, operand: Long, move: Move?): Double? {
    check(!probe.active && !moveActive) { "local-search scoring cannot be nested in a move" }
    val scored = scoringView(obj)
    if (feedsDefinitions(key, move)) return evaluateMove(moveOf(key, operand, move), scored).objectiveDelta
    return when (scored) {
        is LinearObjective -> probe.linearObjectiveDelta(key, operand, move, scored)
        is WeightedClauseScoring -> when {
            MoveSink.isBoolFlip(key) -> scored.deltaBoolFlip(assignment, MoveSink.varOf(key), ::checkScoringWork)
            move is Move.Compound -> scored.delta(assignment, move, ::checkScoringWork)
            else -> 0.0
        }
        is FunctionalObjective -> {
            val indexed = booleanDelta.takeIf { booleanDeltaOf === scored }
            if (indexed != null) {
                val delta = when {
                    MoveSink.isBoolFlip(key) ->
                        indexed.deltaBoolFlip(assignment, MoveSink.varOf(key), ::checkScoringWork)
                    move is Move.Compound -> indexed.delta(assignment, move, ::checkScoringWork)
                    else -> {
                        checkScoringWork()
                        0.0
                    }
                }
                phaseTimer?.recordObjectiveScoring("indexed")
                delta
            } else {
                scored.deltaIfApplied(assignment, moveOf(key, operand, move)).also {
                    phaseTimer?.recordObjectiveScoring("generic")
                }
            }
        }
        is IncrementalObjective -> scored.deltaIfApplied(assignment, moveOf(key, operand, move))
        else -> null
    }
}

internal fun LocalSearchState.feasibleObjectiveDelta(obj: Objective?, key: Long, operand: Long, move: Move?): Double {
    if (feedsDefinitions(key, move) && (obj is LinearObjective || obj is FunctionalObjective)) {
        return evaluateMove(moveOf(key, operand, move), scoringView(obj), feasibleObjective = true).objectiveDelta
    }
    if (netDelta(key, operand, move) > 0L) return Double.POSITIVE_INFINITY
    return obj?.let { objectiveDelta(it, key, operand, move) } ?: 0.0
}

internal fun LocalSearchState.netDelta(key: Long, operand: Long, move: Move?): Long {
    if (needsProbe(key)) return evaluateMove(moveOf(key, operand, move)).netDelta
    var sum = 0L
    forEachFactorDelta(key, operand) { _, d -> sum += d }
    return sum
}

internal fun LocalSearchState.weightedNetDelta(key: Long, operand: Long, move: Move?): Double {
    val w = weights.factorWeights
    // The probe diffs per-factor degrees against the weight vector. Summing a compound's parts, each against the
    // initial state, would double-count intermediate breaks on strongly-coupled chains.
    if (needsProbe(key)) return evaluateMove(moveOf(key, operand, move)).weightedNetDelta
    var sum = 0.0
    forEachFactorDelta(key, operand) { fid, d -> if (d != 0) sum += w[fid] * d }
    return sum
}

internal inline fun LocalSearchState.forEachFactorDelta(
    key: Long,
    operand: Long,
    action: (factorId: Int, delta: Int) -> Unit,
) {
    val v = MoveSink.varOf(key)
    when {
        MoveSink.isIntSet(key) -> forEachIntFactorDelta(v, operand, action)
        MoveSink.isRealSet(key) -> forEachRealFactorDelta(v, Double.fromBits(operand), action)
        else -> forEachBoolFactorDelta(v, action)
    }
}

internal fun LocalSearchState.repairNetDelta(key: Long, operand: Long, move: Move?, weighted: Boolean): Double {
    if (cost == 0L || !probe.hasCumulativeFactors) {
        return if (weighted) weightedNetDelta(key, operand, move) else netDelta(key, operand, move).toDouble()
    }
    if (!needsProbe(key)) return refinedNetDelta(key, operand, weighted && weights.allocated)
    val result = evaluateMove(moveOf(key, operand, move), refineCumulative = true, weightedResidual = weighted)
    val primary = if (weighted) result.weightedNetDelta else result.netDelta.toDouble()
    return primary + result.cumulativeDelta
}

private fun LocalSearchState.refinedNetDelta(key: Long, operand: Long, useWeights: Boolean): Double {
    val w = if (useWeights) weights.factorWeights else null
    val v = MoveSink.varOf(key)
    var sum = 0.0
    when {
        MoveSink.isIntSet(key) -> for (fid in projection.intOccurrences[v]) {
            checkScoringWork()
            val f = factors[fid]
            val d = if (f is RefinedViolationInvariant) {
                f.refinedDeltaIfIntSet(this, fid, v, operand)
            } else {
                f.deltaIfIntSet(this, fid, v, operand).toDouble()
            }
            if (d != 0.0) sum += if (w != null) w[fid] * d else d
        }
        MoveSink.isRealSet(key) -> forEachRealFactorDelta(v, Double.fromBits(operand)) { fid, delta ->
            val d = delta.toDouble()
            if (d != 0.0) sum += if (w != null) w[fid] * d else d
        }
        else -> for (fid in projection.boolOccurrences[v]) {
            checkScoringWork()
            val f = factors[fid]
            val d = if (f is RefinedViolationInvariant) {
                f.refinedDeltaIfBoolFlipped(this, fid, v)
            } else {
                f.deltaIfBoolFlipped(this, fid, v).toDouble()
            }
            if (d != 0.0) sum += if (w != null) w[fid] * d else d
        }
    }
    return sum
}

internal fun LocalSearchState.confChangedAt(sink: MoveSink, index: Int): Boolean =
    sink.compoundOrNullAt(index)?.parts?.all { confChanged(MoveSink.keyOf(it)) } ?: confChanged(sink.keyAt(index))

private fun LocalSearchState.confChanged(key: Long): Boolean = when {
    MoveSink.isIntSet(key) -> intConfChange[MoveSink.varOf(key)]
    MoveSink.isRealSet(key) -> true
    else -> boolConfChange[MoveSink.varOf(key)]
}

internal fun TabuFilter.filterSink(
    state: LocalSearchState,
    sink: MoveSink,
    input: IntArrayList,
    output: IntArrayList,
) {
    output.clear()
    if (tenure <= 0 || input.size == 0) {
        for (i in 0 until input.size) output.add(input[i])
        return
    }
    var anyTabu = false
    for (i in 0 until input.size) {
        if (state.tabu.isTabooAt(sink, input[i], tenure)) {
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
        val isTabu = state.tabu.isTabooAt(sink, idx, tenure)
        if (!isTabu || aspiration.admitsTabuAt(state, sink, idx)) output.add(idx)
    }
    if (output.size == 0) {
        for (i in 0 until input.size) output.add(input[i])
    }
}

private fun AspirationCriterion.admitsTabuAt(state: LocalSearchState, sink: MoveSink, index: Int): Boolean =
    when (this) {
        AspirationCriterion.AllowAllWhenAllTabu -> false
        AspirationCriterion.OrImproving ->
            state.improves(sink.keyAt(index), sink.operandAt(index), sink.compoundOrNullAt(index))
    }

internal fun LocalSearchState.improves(key: Long, operand: Long, move: Move?): Boolean {
    val delta = netDelta(key, operand, move)
    if (delta != 0L || cost != 0L) return delta < 0L
    val objective = shaping.objective ?: return false
    return (objectiveDelta(objective, key, operand, move) ?: 0.0) < 0.0
}
