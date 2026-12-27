package com.eignex.klause.factor.table

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.table.internals.positionsByVariable
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.localsearch.LOCAL_SEARCH_OPERATION_BATCH
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.SteppedIntInvariant
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.util.collections.MutableIntObjectMap

@Suppress("LongParameterList", "TooManyFunctions")
internal class MddInvariant(
    private val seq: IntArray,
    private val numStatesPerLayer: IntArray,
    private val layerStarts: IntArray,
    private val transitions: LongArray,
    private val initial: Int,
    private val accepting: IntArray,
    private val recordStride: Int,
    private val cost: Int,
    private val symbolHi: LongArray? = null,
    private val deterministicCost: Boolean = cost < 0,
) : SteppedIntInvariant {

    private fun recordHi(p: Int): Long = symbolHi?.get(p / recordStride) ?: transitions[p + 1]

    private fun recordMatches(p: Int, symbol: Long): Boolean =
        symbol in transitions[p + 1]..recordHi(p)

    private inline fun forEachRecord(layer: Int, visit: (Int) -> Unit) {
        var record = layerStarts[layer]
        val end = layerStarts[layer + 1]
        while (record < end) {
            visit(record)
            record += recordStride
        }
    }

    // The first record of [layer] leaving [from] on [symbol], or -1.
    private inline fun recordOf(layer: Int, from: Int, symbol: Long, poll: () -> Unit): Int {
        forEachRecord(layer) { record ->
            poll()
            if (transitions[record].toInt() == from && recordMatches(record, symbol)) return record
        }
        return -1
    }

    // A variable repeated across positions falls back to a full DP recompute.
    private val positionsByVar: MutableIntObjectMap<IntArray> = positionsByVariable(seq)

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val st = buildState(state)
        state.refPayload[factorId] = st
        state.factorDegree[factorId] = violationDegree(state, factorId)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        violationDegree(state, factorId) != 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val st = state.refPayload[factorId] as? MddLsState ?: return fullDegree(state)
        return compressViolation(
            st.distance.toLong() + cachedCostGap(state, st),
            state.violationSoftCap,
        )
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val st = state.refPayload[factorId] as MddLsState
        val newDist = if (positionsByVar[intVar] == null) st.distance else distanceWith(state, st, intVar, newValue)
        val gap = when {
            newDist != 0 -> 0L
            positionsByVar[intVar] == null -> cachedCostGap(state, st, intVar, newValue)
            else -> costGap(state, intVar, newValue)
        }
        val degree = newDist.toLong() + gap
        return compressViolation(degree, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        if (state.assignment.intValue(intVar) == oldValue) return 0
        val before = state.factorDegree[factorId]
        val st = state.refPayload[factorId] as MddLsState
        positionsByVar[intVar]?.let { positions ->
            val first = positions.first()
            val last = positions.last()
            for (layer in first until seq.size) {
                val changed = updateLayer(state, st, layer, forward = true)
                if (!changed && layer >= last) break
            }
            for (layer in last downTo 0) {
                val changed = updateLayer(state, st, layer, forward = false)
                if (!changed && layer <= first) break
            }
            st.distance = acceptingDistance(st.forward[seq.size])
            refreshCachedWeights(state, st)
        }
        return violationDegree(state, factorId) - before
    }

    private fun refreshCachedWeights(state: LocalSearchState, st: MddLsState) {
        if (cost < 0 || st.distance != 0) {
            st.weight = null
            st.hasWeightBounds = false
            return
        }
        if (deterministicCost) {
            st.weight = acceptedWeight({}) { state.assignment.intValue(seq[it]) }
            st.hasWeightBounds = false
            return
        }
        st.weight = null
        val bounds = acceptedWeightBounds({}) { state.assignment.intValue(seq[it]) }
        if (bounds == null) {
            st.hasWeightBounds = false
        } else {
            st.minWeight = bounds.first
            st.maxWeight = bounds.second
            st.hasWeightBounds = true
        }
    }

    private fun cachedCostGap(state: LocalSearchState, st: MddLsState, intVar: Int = -1, newValue: Long = 0L): Long {
        val value = if (intVar == cost) newValue else state.assignment.intValue(cost)
        st.weight?.let { weight -> return if (value > weight) value - weight else weight - value }
        if (!st.hasWeightBounds) return 0L
        return when {
            value < st.minWeight -> st.minWeight - value
            value > st.maxWeight -> value - st.maxWeight
            else -> 0L
        }
    }

    private fun updateLayer(state: LocalSearchState, st: MddLsState, layer: Int, forward: Boolean): Boolean {
        val source = if (forward) st.forward[layer] else st.backward[layer + 1]
        val target = if (forward) st.forward[layer + 1] else st.backward[layer]
        st.scratch.fill(seq.size + 1, 0, target.size)
        relaxLayer(source, st.scratch, layer, state.assignment.intValue(seq[layer]), forward) {}
        return copyChanged(st.scratch, target) {}
    }

    // Lowers the distances in [target] to the best way over one record of [layer] from a reached [source] state.
    private inline fun relaxLayer(
        source: IntArray,
        target: IntArray,
        layer: Int,
        symbol: Long,
        forward: Boolean,
        afterRecord: () -> Unit,
    ) {
        val inf = seq.size + 1
        forEachRecord(layer) { record ->
            val from = transitions[record].toInt()
            val to = transitions[record + 2].toInt()
            val base = source[if (forward) from else to]
            if (base < inf) {
                val output = if (forward) to else from
                val distance = base + if (recordMatches(record, symbol)) 0 else 1
                if (distance < target[output]) target[output] = distance
            }
            afterRecord()
        }
    }

    private inline fun copyChanged(scratch: IntArray, target: IntArray, afterState: (Int) -> Unit): Boolean {
        var changed = false
        for (q in target.indices) {
            if (target[q] != scratch[q]) {
                target[q] = scratch[q]
                changed = true
            }
            afterState(q)
        }
        return changed
    }

    override fun applyIntSetSteps(
        state: LocalSearchState,
        factorId: Int,
        intVar: Int,
        oldValue: Long,
    ): Sequence<Unit> = sequence {
        if (state.assignment.intValue(intVar) == oldValue) return@sequence
        val positions = positionsByVar[intVar] ?: return@sequence
        val st = state.refPayload[factorId] as MddLsState
        val first = positions.first()
        val last = positions.last()
        // Propagate to stability only after crossing every changed occurrence. A stable layer
        // between two aliased positions cannot establish that the remaining layers are unchanged.
        for (layer in first until seq.size) {
            var changed = false
            for (step in updateLayerSteps(state, st, layer, forward = true)) {
                if (step == null) yield(Unit) else changed = step
            }
            if (!changed && layer >= last) break
        }
        for (layer in last downTo 0) {
            var changed = false
            for (step in updateLayerSteps(state, st, layer, forward = false)) {
                if (step == null) yield(Unit) else changed = step
            }
            if (!changed && layer <= first) break
        }
        var best = seq.size + 1
        for (position in accepting.indices) {
            val q = accepting[position]
            if (q < st.forward[seq.size].size) best = minOf(best, st.forward[seq.size][q])
            if (position % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(Unit)
        }
        st.distance = best
        st.weight = null
        st.hasWeightBounds = false
        if (cost >= 0 && best == 0) {
            if (!deterministicCost) {
                yieldAll(refreshWeightBoundsSteps(state, st))
                return@sequence
            }
            var current = initial
            var weight = 0L
            var work = 0
            for (layer in seq.indices) {
                val record = recordOf(layer, current, state.assignment.intValue(seq[layer])) {
                    if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                        yield(Unit)
                        work = 0
                    }
                }
                if (record < 0) return@sequence
                if (recordStride == 4) weight += transitions[record + 3]
                current = transitions[record + 2].toInt()
            }
            for (position in accepting.indices) {
                if (accepting[position] == current) {
                    st.weight = weight
                    break
                }
                if (position % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(Unit)
            }
        }
    }

    private fun updateLayerSteps(
        state: LocalSearchState,
        st: MddLsState,
        layer: Int,
        forward: Boolean,
    ): Sequence<Boolean?> = sequence {
        val source = if (forward) st.forward[layer] else st.backward[layer + 1]
        val target = if (forward) st.forward[layer + 1] else st.backward[layer]
        val scratch = st.scratch
        val inf = seq.size + 1
        for (start in target.indices step LOCAL_SEARCH_OPERATION_BATCH) {
            scratch.fill(inf, start, minOf(start + LOCAL_SEARCH_OPERATION_BATCH, target.size))
            yield(null)
        }
        var work = 0
        relaxLayer(source, scratch, layer, state.assignment.intValue(seq[layer]), forward) {
            if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                yield(null)
                work = 0
            }
        }
        val changed = copyChanged(scratch, target) { q -> if (q % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(null) }
        yield(changed)
    }

    private fun fullDegree(state: LocalSearchState): Int = compressViolation(
        acceptDistance({}) { state.assignment.intValue(seq[it]) }.toLong() + costGap(state, -1, 0L),
        state.violationSoftCap,
    )

    // Distance of the cost variable from the accepted path weight (or the min/max accepting path weight interval
    // for a non-deterministic diagram, whose exact attainability is certified by MddPropagator).
    private fun costGap(state: LocalSearchState, intVar: Int, newValue: Long): Long {
        if (cost < 0) return 0L
        val c = if (intVar == cost) newValue else state.assignment.intValue(cost)
        if (deterministicCost) {
            val weight = acceptedWeight(state::checkScoringWork) { i ->
                if (seq[i] == intVar) newValue else state.assignment.intValue(seq[i])
            } ?: return 0L
            return if (c > weight) c - weight else weight - c
        }
        val (minW, maxW) = acceptedWeightBounds(state::checkScoringWork) { i ->
            if (seq[i] == intVar) newValue else state.assignment.intValue(seq[i])
        } ?: return 0L
        return when {
            c < minW -> minW - c
            c > maxW -> c - maxW
            else -> 0L
        }
    }

    // Polynomial O(n * E) min/max accepting path weights for `symbolAt`, or null when the word is not accepted.
    private inline fun acceptedWeightBounds(poll: () -> Unit, symbolAt: (Int) -> Long): Pair<Long, Long>? {
        val inf = Long.MAX_VALUE / 4
        if (initial !in 0 until numStatesPerLayer[0]) return null
        var minCur = LongArray(numStatesPerLayer[0]) { inf }
        var maxCur = LongArray(numStatesPerLayer[0]) { -inf }
        minCur[initial] = 0L
        maxCur[initial] = 0L
        for (layer in seq.indices) {
            val sym = symbolAt(layer)
            val numN = numStatesPerLayer[layer + 1]
            val minNext = LongArray(numN) { inf }
            val maxNext = LongArray(numN) { -inf }
            forEachRecord(layer) { record ->
                poll()
                val src = transitions[record].toInt()
                if (src !in minCur.indices || minCur[src] == inf || !recordMatches(record, sym)) return@forEachRecord
                val dst = transitions[record + 2].toInt()
                if (dst !in 0 until numN) return@forEachRecord
                val ww = if (recordStride == 4) transitions[record + 3] else 0L
                minNext[dst] = minOf(minNext[dst], minCur[src] + ww)
                maxNext[dst] = maxOf(maxNext[dst], maxCur[src] + ww)
            }
            minCur = minNext
            maxCur = maxNext
        }
        var lo = inf
        var hi = -inf
        for (s in accepting) {
            poll()
            if (s in minCur.indices && minCur[s] != inf) {
                lo = minOf(lo, minCur[s])
                hi = maxOf(hi, maxCur[s])
            }
        }
        return if (lo == inf) null else lo to hi
    }

    // Resumable O(n * E) weight-bounds sweep for `applyIntSetSteps` so non-deterministic updates observe cancellation.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun refreshWeightBoundsSteps(state: LocalSearchState, st: MddLsState): Sequence<Unit> = sequence {
        val inf = Long.MAX_VALUE / 4
        if (initial !in 0 until numStatesPerLayer[0]) return@sequence
        var minCur = LongArray(numStatesPerLayer[0]) { inf }
        var maxCur = LongArray(numStatesPerLayer[0]) { -inf }
        minCur[initial] = 0L
        maxCur[initial] = 0L
        var work = 0
        for (layer in seq.indices) {
            val sym = state.assignment.intValue(seq[layer])
            val numN = numStatesPerLayer[layer + 1]
            val minNext = LongArray(numN) { inf }
            val maxNext = LongArray(numN) { -inf }
            var record = layerStarts[layer]
            val end = layerStarts[layer + 1]
            while (record < end) {
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val src = transitions[record].toInt()
                if (src in minCur.indices && minCur[src] != inf && recordMatches(record, sym)) {
                    val dst = transitions[record + 2].toInt()
                    if (dst in 0 until numN) {
                        val ww = if (recordStride == 4) transitions[record + 3] else 0L
                        minNext[dst] = minOf(minNext[dst], minCur[src] + ww)
                        maxNext[dst] = maxOf(maxNext[dst], maxCur[src] + ww)
                    }
                }
                record += recordStride
            }
            minCur = minNext
            maxCur = maxNext
        }
        var lo = inf
        var hi = -inf
        for (s in accepting) {
            if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                yield(Unit)
                work = 0
            }
            if (s in minCur.indices && minCur[s] != inf) {
                lo = minOf(lo, minCur[s])
                hi = maxOf(hi, maxCur[s])
            }
        }
        if (lo != inf) {
            st.minWeight = lo
            st.maxWeight = hi
            st.hasWeightBounds = true
        }
    }

    // The weight of the path the word `symbolAt` traces, or null when it is not accepted.
    private inline fun acceptedWeight(poll: () -> Unit, symbolAt: (Int) -> Long): Long? {
        var current = initial
        var weight = 0L
        for (i in seq.indices) {
            val record = recordOf(i, current, symbolAt(i), poll)
            if (record < 0) return null
            if (recordStride == 4) weight += transitions[record + 3]
            current = transitions[record + 2].toInt()
        }
        return if (accepting.any {
                poll()
                it == current
            }) weight else null
    }

    private fun buildState(state: LocalSearchState): MddLsState {
        val n = seq.size
        fun unreached() = Array(n + 1) { layer -> IntArray(numStatesPerLayer[layer]) { n + 1 } }
        val st = MddLsState(forward = unreached(), backward = unreached())
        if (initial < st.forward[0].size) st.forward[0][initial] = 0
        for (s in accepting) if (s < st.backward[n].size) st.backward[n][s] = 0
        for (layer in 0 until n) updateLayer(state, st, layer, forward = true)
        for (layer in n - 1 downTo 0) updateLayer(state, st, layer, forward = false)
        st.distance = acceptingDistance(st.forward[n])
        refreshCachedWeights(state, st)
        return st
    }

    // Min symbol changes that turn the word `symbolAt` spells into an accepted one, or seq.size + 1.
    private inline fun acceptDistance(poll: () -> Unit, symbolAt: (Int) -> Long): Int {
        val inf = seq.size + 1
        var reached = IntArray(numStatesPerLayer[0]) { inf }
        if (initial < reached.size) reached[initial] = 0
        for (layer in seq.indices) {
            val next = IntArray(numStatesPerLayer[layer + 1]) { inf }
            relaxLayer(reached, next, layer, symbolAt(layer), forward = true, afterRecord = poll)
            reached = next
        }
        return acceptingDistance(reached)
    }

    private fun distanceWith(state: LocalSearchState, st: MddLsState, intVar: Int, newValue: Long): Int {
        val positions = positionsByVar[intVar]
        if (positions == null || positions.size != 1) {
            return acceptDistance(state::checkScoringWork) {
                if (seq[it] == intVar) newValue else state.assignment.intValue(seq[it])
            }
        }
        val p = positions[0]
        val inf = seq.size + 1
        var best = inf
        forEachRecord(p) { rec ->
            state.checkScoringWork()
            val from = transitions[rec].toInt()
            val to = transitions[rec + 2].toInt()
            val fq = st.forward[p][from]
            val bq = st.backward[p + 1][to]
            if (fq < inf && bq < inf) {
                val cand = fq + (if (recordMatches(rec, newValue)) 0 else 1) + bq
                if (cand < best) best = cand
            }
        }
        return best
    }

    private fun acceptingDistance(last: IntArray): Int {
        var best = seq.size + 1
        for (s in accepting) if (s < last.size && last[s] < best) best = last[s]
        return best
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        if (cost >= 0) {
            // An accepted word whose cost is off is repaired by setting the cost to an attainable path weight.
            if (deterministicCost) {
                val weight = acceptedWeight(state::checkScoringWork) { state.assignment.intValue(seq[it]) }
                if (weight != null) {
                    if (weight in state.rootDomains[cost]) sink.addChannelingIntSet(state, cost, weight)
                    return
                }
            } else {
                val bounds = acceptedWeightBounds(state::checkScoringWork) { state.assignment.intValue(seq[it]) }
                if (bounds != null) {
                    val costDom = state.rootDomains[cost]
                    if (bounds.first in costDom) sink.addChannelingIntSet(state, cost, bounds.first)
                    if (bounds.second != bounds.first && bounds.second in costDom) {
                        sink.addChannelingIntSet(state, cost, bounds.second)
                    }
                    return
                }
            }
        }
        if (seq.isEmpty()) return
        val path = IntArray(seq.size + 1)
        path[0] = initial
        for (i in 0 until seq.size) {
            val record = recordOf(i, path[i], state.assignment.intValue(seq[i]), state::checkScoringWork)
            if (record < 0) {
                proposeAlternatives(state, sink, i, path[i]) { true }
                return
            }
            path[i + 1] = transitions[record + 2].toInt()
        }
        val last = seq.size - 1
        proposeAlternatives(state, sink, last, path[last]) { dst -> accepting.any { it == dst } }
    }

    // Offers every other symbol of [layer] on a record from [from] to a state [admits] accepts.
    private inline fun proposeAlternatives(
        state: LocalSearchState,
        sink: MoveSink,
        layer: Int,
        from: Int,
        admits: (Int) -> Boolean,
    ) {
        val variable = seq[layer]
        val symbol = state.assignment.intValue(variable)
        val domain = state.rootDomains[variable]
        forEachRecord(layer) { record ->
            state.checkScoringWork()
            if (transitions[record].toInt() == from && admits(transitions[record + 2].toInt())) {
                val alternative = pickAlternativeInRange(domain, transitions[record + 1], recordHi(record), symbol)
                if (alternative != null) sink.addChannelingIntSet(state, variable, alternative)
            }
        }
    }

    private fun pickAlternativeInRange(d: IntDomain, lo: Long, hi: Long, exclude: Long): Long? {
        if (!d.overlapsRange(lo, hi)) return null
        val first = d.ceilingOrNull(lo)?.takeIf { it <= hi } ?: return null
        if (first != exclude) return first
        val last = d.floorOrNull(hi)?.takeIf { it >= lo } ?: return null
        return if (last != exclude) last else null
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val n = seq.size
        val path = IntArray(n + 1)
        path[0] = initial
        for (i in 0 until n) {
            val record = recordOf(i, path[i], state.assignment.intValue(seq[i]), state::checkScoringWork)
            if (record < 0) return
            path[i + 1] = transitions[record + 2].toInt()
        }
        if (accepting.none { it == path[n] }) return
        attemptMoves(AUTOMATON_STRUCTURED_MOVE_CAP, AUTOMATON_MOVE_ATTEMPT_STRIDE) {
            val i = state.rng.nextInt(n)
            val cur = state.assignment.intValue(seq[i])
            val from = path[i]
            val to = path[i + 1]
            val record = if (recordStride < 4) -1 else recordOf(i, from, cur, state::checkScoringWork)
            val curWeight = if (record < 0) 0L else transitions[record + 3]
            val d = state.rootDomains[seq[i]]
            var pick = 0L
            var hasPick = false
            var seen = 0
            forEachRecord(i) { p ->
                state.checkScoringWork()
                val sameCost = recordStride < 4 || transitions[p + 3] == curWeight
                if (transitions[p].toInt() == from && transitions[p + 2].toInt() == to && sameCost) {
                    val alt = pickAlternativeInRange(d, transitions[p + 1], recordHi(p), cur)
                    if (alt != null) {
                        seen++
                        if (state.rng.nextInt(seen) == 0) {
                            pick = alt
                            hasPick = true
                        }
                    }
                }
            }
            if (!hasPick) return@attemptMoves false
            sink.addChannelingIntSet(state, seq[i], pick)
            true
        }
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        val n = seq.size
        val fwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        if (initial < fwd[0].size) fwd[0][initial] = true
        for (i in 0 until n) {
            forEachRecord(i) { p ->
                val from = transitions[p].toInt()
                val to = transitions[p + 2].toInt()
                if (from < fwd[i].size && fwd[i][from] &&
                    mddPickAllowed(state, seq, i, transitions[p + 1], recordHi(p)) != null
                ) {
                    fwd[i + 1][to] = true
                }
            }
        }
        var target = -1
        for (s in accepting) {
            if (s < fwd[n].size && fwd[n][s]) {
                target = s
                break
            }
        }
        if (target == -1) return false
        val chosen = LongArray(n)
        var totalWeight = 0L
        var t = target
        for (i in n - 1 downTo 0) {
            var fs = 0L
            var found = false
            var ff = -1
            var fw = 0L
            var p = layerStarts[i]
            val end = layerStarts[i + 1]
            while (p < end) {
                val from = transitions[p].toInt()
                if (transitions[p + 2].toInt() == t && from < fwd[i].size && fwd[i][from]) {
                    val sym = mddPickAllowed(state, seq, i, transitions[p + 1], recordHi(p))
                    if (sym != null) {
                        fs = sym
                        found = true
                        ff = from
                        fw = if (recordStride == 4) transitions[p + 3] else 0L
                        break
                    }
                }
                p += recordStride
            }
            if (!found) return false
            chosen[i] = fs
            totalWeight += fw
            t = ff
        }
        if (cost >= 0) {
            if (state.assumptions.isFrozenInt(cost)) {
                if (state.assignment.intValue(cost) != totalWeight) return false
            } else {
                if (totalWeight !in state.rootDomains[cost]) return false
            }
        }
        for (i in 0 until n) {
            if (!state.assumptions.isFrozenInt(seq[i])) state.assignment.setInt(seq[i], chosen[i])
        }
        if (cost >= 0 && !state.assumptions.isFrozenInt(cost)) state.assignment.setInt(cost, totalWeight)
        return true
    }
}

private fun mddPickAllowed(
    state: LocalSearchState,
    seq: IntArray,
    i: Int,
    lo: Long,
    hi: Long,
): Long? {
    val v = seq[i]
    if (state.assumptions.isFrozenInt(v)) {
        val cur = state.assignment.intValue(v)
        return if (cur in lo..hi) cur else null
    }
    val d = state.rootDomains[v]
    if (!d.overlapsRange(lo, hi)) return null
    val cur = state.assignment.intValue(v)
    if (cur in lo..hi && cur in d) return cur
    return d.ceilingOrNull(lo)?.takeIf { it <= hi }
}

// Kept so a single-symbol move recombines one layer in O(Q·Σ) instead of resweeping the DP.
// `forward(i)(q)`: min symbol changes over layers `0 until i` to reach `q` from `initial`.
// `backward(i)(q)`: min symbol changes over layers `i until n` to drive `q` to an accepting state.
private class MddLsState(val forward: Array<IntArray>, val backward: Array<IntArray>) {
    val scratch = IntArray(forward.maxOf { it.size })
    var distance = 0
    var weight: Long? = null
    var minWeight: Long = 0L
    var maxWeight: Long = 0L
    var hasWeightBounds: Boolean = false
}
