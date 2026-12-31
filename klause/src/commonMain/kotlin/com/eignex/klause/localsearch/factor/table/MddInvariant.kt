package com.eignex.klause.localsearch.factor.table

import com.eignex.klause.factor.table.AUTOMATON_MOVE_ATTEMPT_STRIDE
import com.eignex.klause.factor.table.AUTOMATON_STRUCTURED_MOVE_CAP
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.internals.PathWeightExtrema
import com.eignex.klause.factor.table.internals.PathWeightRange
import com.eignex.klause.factor.table.internals.WidePathWeightExtrema
import com.eignex.klause.factor.table.internals.positionsByVariable
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.LocalSearchStepBatch
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.SteppedIntInvariant
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedDistance
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.toLongSaturated

@Suppress("TooManyFunctions")
internal class MddInvariant(private val mdd: Mdd) : SteppedIntInvariant {
    private val n = mdd.seq.size

    private fun recordMatches(p: Int, symbol: Long): Boolean =
        symbol in mdd.transitions[p + 1]..mdd.recordSymbolHi(p)

    private inline fun forEachMatch(
        layer: Int,
        symbol: Long,
        poll: () -> Unit,
        visit: (from: Int, to: Int, weight: Long) -> Unit,
    ) {
        mdd.forEachRecord(layer) { record ->
            poll()
            val from = mdd.transitions[record].toInt()
            val to = mdd.transitions[record + 2].toInt()
            if (from in 0 until mdd.numStatesPerLayer[layer] && to in 0 until mdd.numStatesPerLayer[layer + 1] &&
                recordMatches(record, symbol)
            ) {
                visit(from, to, if (mdd.recordStride == 4) mdd.transitions[record + 3] else 0L)
            }
        }
    }

    // The first record of [layer] leaving [from] on [symbol], or -1.
    private inline fun recordOf(layer: Int, from: Int, symbol: Long, poll: () -> Unit): Int {
        mdd.forEachRecord(layer) { record ->
            poll()
            if (mdd.transitions[record].toInt() == from && recordMatches(record, symbol)) return record
        }
        return -1
    }

    // A variable repeated across positions falls back to a full DP recompute.
    private val positionsByVar: MutableIntObjectMap<IntArray> = positionsByVariable(mdd.seq)

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val st = buildState { fresh, layer, forward -> updateLayer(state, fresh, layer, forward) {} }
        st.distance = acceptingDistance(st.forward[n]) {}
        st.costRange = currentCostRange(state, st) {}
        st.costGap = currentCostGap(state, st) {}
        state.refPayload[factorId] = st
        state.factorDegree[factorId] = violationDegree(state, factorId)
    }

    override fun initializeSteps(state: LocalSearchState, factorId: Int, work: WorkMeter?): Sequence<Unit> = sequence {
        val batch = LocalSearchStepBatch(work)
        val st = buildState { fresh, layer, forward -> updateLayerSteps(state, fresh, layer, forward, batch) }
        refreshDistanceSteps(st, batch)
        refreshCostRangeSteps(state, st, batch)
        refreshCostGapSteps(state, st, batch)
        batch.flush()
        state.refPayload[factorId] = st
        state.factorDegree[factorId] = violationDegree(state, factorId)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        violationDegree(state, factorId) != 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val st = state.refPayload[factorId] as? MddLsState ?: return fullDegree(state)
        return compressViolation(
            saturatedAdd(st.distance.toLong(), st.costGap),
            state.violationSoftCap,
        )
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val st = state.refPayload[factorId] as MddLsState
        val newDist = if (positionsByVar[intVar] == null) st.distance else distanceWith(state, st, intVar, newValue)
        val gap = when {
            newDist != 0 -> 0L
            positionsByVar[intVar] == null -> if (intVar == mdd.cost) {
                cachedCostGap(state, st, intVar, newValue)
            } else {
                st.costGap
            }
            else -> costGap(state, intVar, newValue)
        }
        val degree = saturatedAdd(newDist.toLong(), gap)
        return compressViolation(degree, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        if (state.assignment.intValue(intVar) == oldValue) return
        val st = state.refPayload[factorId] as MddLsState
        val positions = positionsByVar[intVar]
        if (positions != null) {
            sweepChanged(positions) { layer, forward -> updateLayer(state, st, layer, forward) {} }
            st.distance = acceptingDistance(st.forward[n]) {}
            st.costRange = currentCostRange(state, st) {}
        }
        if (positions != null || intVar == mdd.cost) st.costGap = currentCostGap(state, st) {}
    }

    private inline fun currentCostRange(state: LocalSearchState, st: MddLsState, poll: () -> Unit): PathWeightRange? =
        if (mdd.cost < 0 || st.distance != 0) null
        else acceptedCostRange(poll) { state.assignment.intValue(mdd.seq[it]) }

    private inline fun currentCostGap(state: LocalSearchState, st: MddLsState, poll: () -> Unit): Long {
        if (mdd.cost < 0 || st.distance != 0) return 0L
        val range = st.costRange ?: return 0L
        return costGapFromRange(range, state.assignment.intValue(mdd.cost), poll) {
            state.assignment.intValue(mdd.seq[it])
        }
    }

    private fun cachedCostGap(state: LocalSearchState, st: MddLsState, intVar: Int, newValue: Long): Long {
        val range = st.costRange ?: return 0L
        val value = if (intVar == mdd.cost) newValue else state.assignment.intValue(mdd.cost)
        return costGapFromRange(range, value, state::checkScoringWork) { state.assignment.intValue(mdd.seq[it]) }
    }

    private inline fun updateLayer(
        state: LocalSearchState,
        st: MddLsState,
        layer: Int,
        forward: Boolean,
        poll: () -> Unit,
    ): Boolean {
        val source = if (forward) st.forward[layer] else st.backward[layer + 1]
        val target = if (forward) st.forward[layer + 1] else st.backward[layer]
        st.scratch.fill(n + 1, 0, target.size)
        relaxLayer(source, st.scratch, layer, state.assignment.intValue(mdd.seq[layer]), forward, poll)
        return copyChanged(st.scratch, target, poll)
    }

    // Updates the layers a move at `positions` can reach. A layer that did not change stops the sweep only after
    // every changed position is crossed: a stable layer between two of them says nothing about the layers beyond.
    private inline fun sweepChanged(positions: IntArray, update: (layer: Int, forward: Boolean) -> Boolean) {
        val first = positions.first()
        val last = positions.last()
        for (layer in first until n) {
            if (!update(layer, true) && layer >= last) break
        }
        for (layer in last downTo 0) {
            if (!update(layer, false) && layer <= first) break
        }
    }

    // Lowers the distances in [target] to the best way over one record of [layer] from a reached [source] state.
    private inline fun relaxLayer(
        source: IntArray,
        target: IntArray,
        layer: Int,
        symbol: Long,
        forward: Boolean,
        poll: () -> Unit,
    ) {
        val inf = n + 1
        mdd.forEachRecord(layer) { record ->
            val from = mdd.transitions[record].toInt()
            val to = mdd.transitions[record + 2].toInt()
            val base = source[if (forward) from else to]
            if (base < inf) {
                val output = if (forward) to else from
                val distance = base + if (recordMatches(record, symbol)) 0 else 1
                if (distance < target[output]) target[output] = distance
            }
            poll()
        }
    }

    private inline fun copyChanged(scratch: IntArray, target: IntArray, poll: () -> Unit): Boolean {
        var changed = false
        for (q in target.indices) {
            if (target[q] != scratch[q]) {
                target[q] = scratch[q]
                changed = true
            }
            poll()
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
        val positions = positionsByVar[intVar]
        if (positions == null && intVar != mdd.cost) return@sequence
        val st = state.refPayload[factorId] as MddLsState
        val batch = LocalSearchStepBatch()
        if (positions != null) {
            sweepChanged(positions) { layer, forward -> updateLayerSteps(state, st, layer, forward, batch) }
            refreshDistanceSteps(st, batch)
            refreshCostRangeSteps(state, st, batch)
        }
        refreshCostGapSteps(state, st, batch)
    }

    // The stepped forms run the same kernels and yield once per batch. A batch spans the whole update, so a deep
    // diagram of small layers yields too. Each is a function of its own to keep the sequence bodies within the size
    // the JIT compiles.
    private suspend fun SequenceScope<Unit>.updateLayerSteps(
        state: LocalSearchState,
        st: MddLsState,
        layer: Int,
        forward: Boolean,
        batch: LocalSearchStepBatch,
    ): Boolean = updateLayer(state, st, layer, forward) { if (batch.isFull()) yield(Unit) }

    private suspend fun SequenceScope<Unit>.refreshDistanceSteps(st: MddLsState, batch: LocalSearchStepBatch) {
        st.distance = acceptingDistance(st.forward[n]) { if (batch.isFull()) yield(Unit) }
    }

    private suspend fun SequenceScope<Unit>.refreshCostRangeSteps(
        state: LocalSearchState,
        st: MddLsState,
        batch: LocalSearchStepBatch,
    ) {
        st.costRange = currentCostRange(state, st) { if (batch.isFull()) yield(Unit) }
    }

    private suspend fun SequenceScope<Unit>.refreshCostGapSteps(
        state: LocalSearchState,
        st: MddLsState,
        batch: LocalSearchStepBatch,
    ) {
        st.costGap = currentCostGap(state, st) { if (batch.isFull()) yield(Unit) }
    }

    private fun fullDegree(state: LocalSearchState): Int = compressViolation(
        saturatedAdd(acceptDistance({}) { state.assignment.intValue(mdd.seq[it]) }.toLong(), costGap(state, -1, 0L)),
        state.violationSoftCap,
    )

    // Distance of the cost variable from the closest accepting path's weight; `intVar` -1 means the current
    // assignment. Zero while the word is not accepted, which the accept distance already charges.
    private fun costGap(state: LocalSearchState, intVar: Int, newValue: Long): Long {
        if (mdd.cost < 0) return 0L
        val poll: () -> Unit = if (intVar >= 0) state::checkScoringWork else ({})
        val range = acceptedCostRange(poll) { i ->
            if (mdd.seq[i] == intVar) newValue else state.assignment.intValue(mdd.seq[i])
        } ?: return 0L
        val c = if (intVar == mdd.cost) newValue else state.assignment.intValue(mdd.cost)
        return costGapFromRange(range, c, poll) { i ->
            if (mdd.seq[i] == intVar) newValue else state.assignment.intValue(mdd.seq[i])
        }
    }

    @Suppress("ReturnCount")
    private inline fun costGapFromRange(
        range: PathWeightRange,
        costValue: Long,
        poll: () -> Unit,
        symbolAt: (Int) -> Long,
    ): Long {
        if (range is PathWeightRange.Narrow) {
            if (range.min == range.max || costValue <= range.min) return saturatedDistance(costValue, range.min)
            if (costValue >= range.max) return saturatedDistance(costValue, range.max)
            val gap = closestPathGapLong(costValue, range.min, range.max, poll, symbolAt)
            if (gap != WIDE_PATH_WEIGHT) return gap
        }
        val target = bigIntOf(costValue)
        val min = range.wideMin
        val max = range.wideMax
        if (min == max || target <= min) return bigDistanceSaturated(target, min)
        if (target >= max) return bigDistanceSaturated(target, max)
        return closestPathGapBig(target, min, max, poll, symbolAt)
    }

    // Min/max accepting path weight over all paths matching `symbolAt`, or null when the word is not accepted.
    private inline fun acceptedCostRange(poll: () -> Unit, symbolAt: (Int) -> Long): PathWeightRange? {
        val prefix = PathWeightExtrema(mdd.numStatesPerLayer)
        if (mdd.initial in 0 until mdd.numStatesPerLayer[0]) prefix.seed(0, mdd.initial)
        for (i in 0 until n) {
            forEachMatch(i, symbolAt(i), poll) { from, to, weight ->
                if (prefix.reaches(i, from) && !prefix.extend(i, from, weight, i + 1, to)) {
                    return acceptedCostRangeWide(poll, symbolAt)
                }
            }
        }
        return prefix.rangeOver(n, mdd.accepting, poll)
    }

    private inline fun acceptedCostRangeWide(poll: () -> Unit, symbolAt: (Int) -> Long): PathWeightRange? {
        val prefix = WidePathWeightExtrema(mdd.numStatesPerLayer)
        if (mdd.initial in 0 until mdd.numStatesPerLayer[0]) prefix.seed(0, mdd.initial)
        for (i in 0 until n) {
            forEachMatch(i, symbolAt(i), poll) { from, to, weight ->
                if (prefix.reaches(i, from)) prefix.extend(i, from, weight, i + 1, to)
            }
        }
        return prefix.rangeOver(n, mdd.accepting, poll)
    }

    // Carries a set of path weights per state from the initial state through the word, or none without a [start].
    private inline fun <reified S : Any> carryWeights(
        start: S?,
        poll: () -> Unit,
        symbolAt: (Int) -> Long,
        extend: (weights: S, weight: Long, layer: Int, to: Int, next: Array<S?>) -> Unit,
    ): Array<S?> {
        var current = arrayOfNulls<S>(mdd.numStatesPerLayer[0])
        if (start != null) current[mdd.initial] = start
        for (i in mdd.seq.indices) {
            val next = arrayOfNulls<S>(mdd.numStatesPerLayer[i + 1])
            forEachMatch(i, symbolAt(i), poll) { from, to, weight ->
                val weights = current[from]
                if (weights != null) extend(weights, weight, i + 1, to, next)
            }
            current = next
        }
        return current
    }

    // Closest distance from `target` to any accepting path weight matching `symbolAt`, knowing `minW < target < maxW`.
    // `WIDE_PATH_WEIGHT` when a weight along the way leaves `Long`.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private inline fun closestPathGapLong(
        target: Long,
        minW: Long,
        maxW: Long,
        poll: () -> Unit,
        symbolAt: (Int) -> Long,
    ): Long {
        val suffix = PathWeightExtrema(mdd.numStatesPerLayer)
        for (s in mdd.accepting) {
            poll()
            if (s in 0 until mdd.numStatesPerLayer[n]) suffix.seed(n, s)
        }
        for (i in n - 1 downTo 0) {
            forEachMatch(i, symbolAt(i), poll) { from, to, weight ->
                if (suffix.reaches(i + 1, to) && !suffix.extend(i + 1, to, weight, i, from)) return WIDE_PATH_WEIGHT
            }
        }
        var best = minOf(saturatedDistance(target, minW), saturatedDistance(target, maxW))
        val started = mdd.initial in 0 until mdd.numStatesPerLayer[0] && suffix.reaches(0, mdd.initial)
        val start = if (started) LongHashSet().apply { add(0L) } else null
        val last = carryWeights(start, poll, symbolAt) { weights, weight, layer, to, next ->
            if (!suffix.reaches(layer, to)) return@carryWeights
            weights.forEach { prefix ->
                poll()
                val nw = addExactOrNull(prefix, weight)
                val lo = if (nw == null) null else addExactOrNull(nw, suffix.min(layer, to))
                val hi = if (nw == null) null else addExactOrNull(nw, suffix.max(layer, to))
                if (nw == null || lo == null || hi == null) return WIDE_PATH_WEIGHT
                val minPossible = when {
                    target < lo -> saturatedDistance(target, lo)
                    target > hi -> saturatedDistance(target, hi)
                    else -> 0L
                }
                if (minPossible < best) {
                    val bucket = next[to] ?: LongHashSet().also { next[to] = it }
                    bucket.add(nw)
                }
            }
        }
        for (s in mdd.accepting) {
            val weights = (if (s in last.indices) last[s] else null) ?: continue
            weights.forEach { w ->
                poll()
                val d = saturatedDistance(target, w)
                if (d < best) best = d
            }
        }
        return best
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private inline fun closestPathGapBig(
        target: BigInt,
        minW: BigInt,
        maxW: BigInt,
        poll: () -> Unit,
        symbolAt: (Int) -> Long,
    ): Long {
        val suffix = WidePathWeightExtrema(mdd.numStatesPerLayer)
        for (s in mdd.accepting) {
            poll()
            if (s in 0 until mdd.numStatesPerLayer[n]) suffix.seed(n, s)
        }
        for (i in n - 1 downTo 0) {
            forEachMatch(i, symbolAt(i), poll) { from, to, weight ->
                if (suffix.reaches(i + 1, to)) suffix.extend(i + 1, to, weight, i, from)
            }
        }
        val dMin = (target - minW).abs()
        val dMax = (target - maxW).abs()
        var best = if (dMin < dMax) dMin else dMax
        val started = mdd.initial in 0 until mdd.numStatesPerLayer[0] && suffix.reaches(0, mdd.initial)
        val start = if (started) hashSetOf(BIG_ZERO) else null
        val last = carryWeights(start, poll, symbolAt) { weights, weight, layer, to, next ->
            if (!suffix.reaches(layer, to)) return@carryWeights
            val wide = bigIntOf(weight)
            for (prefix in weights) {
                poll()
                val nw = prefix + wide
                val lo = nw + suffix.min(layer, to)
                val hi = nw + suffix.max(layer, to)
                val minPossible = when {
                    target < lo -> lo - target
                    target > hi -> target - hi
                    else -> BIG_ZERO
                }
                if (minPossible < best) {
                    val bucket = next[to] ?: HashSet<BigInt>().also { next[to] = it }
                    bucket.add(nw)
                }
            }
        }
        for (s in mdd.accepting) {
            val weights = (if (s in last.indices) last[s] else null) ?: continue
            for (w in weights) {
                poll()
                val d = (target - w).abs()
                if (d < best) best = d
            }
        }
        return best.toLongSaturated()
    }

    private fun bigDistanceSaturated(a: BigInt, b: BigInt): Long = (a - b).abs().toLongSaturated()

    private fun unreachedDistances(): Array<IntArray> =
        Array(n + 1) { layer -> IntArray(mdd.numStatesPerLayer[layer]) { n + 1 } }

    private inline fun buildState(update: (st: MddLsState, layer: Int, forward: Boolean) -> Unit): MddLsState {
        val st = MddLsState(unreachedDistances(), unreachedDistances())
        if (mdd.initial < st.forward[0].size) st.forward[0][mdd.initial] = 0
        for (s in mdd.accepting) if (s < st.backward[n].size) st.backward[n][s] = 0
        for (layer in 0 until n) update(st, layer, true)
        for (layer in n - 1 downTo 0) update(st, layer, false)
        return st
    }

    // Min symbol changes that turn the word `symbolAt` spells into an accepted one, or seq.size + 1.
    private inline fun acceptDistance(poll: () -> Unit, symbolAt: (Int) -> Long): Int {
        val inf = n + 1
        var reached = IntArray(mdd.numStatesPerLayer[0]) { inf }
        if (mdd.initial < reached.size) reached[mdd.initial] = 0
        for (layer in mdd.seq.indices) {
            val next = IntArray(mdd.numStatesPerLayer[layer + 1]) { inf }
            relaxLayer(reached, next, layer, symbolAt(layer), forward = true, poll = poll)
            reached = next
        }
        return acceptingDistance(reached, poll)
    }

    private fun distanceWith(state: LocalSearchState, st: MddLsState, intVar: Int, newValue: Long): Int {
        val positions = positionsByVar[intVar]
        if (positions == null || positions.size != 1) {
            return acceptDistance(state::checkScoringWork) {
                if (mdd.seq[it] == intVar) newValue else state.assignment.intValue(mdd.seq[it])
            }
        }
        val p = positions[0]
        val inf = n + 1
        var best = inf
        mdd.forEachRecord(p) { rec ->
            state.checkScoringWork()
            val from = mdd.transitions[rec].toInt()
            val to = mdd.transitions[rec + 2].toInt()
            val fq = st.forward[p][from]
            val bq = st.backward[p + 1][to]
            if (fq < inf && bq < inf) {
                val cand = fq + (if (recordMatches(rec, newValue)) 0 else 1) + bq
                if (cand < best) best = cand
            }
        }
        return best
    }

    private inline fun acceptingDistance(last: IntArray, poll: () -> Unit): Int {
        var best = n + 1
        for (s in mdd.accepting) {
            poll()
            if (s < last.size && last[s] < best) best = last[s]
        }
        return best
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        if (mdd.cost >= 0) {
            // An accepted word whose cost is off is repaired by setting the cost to an attainable path weight.
            val range = acceptedCostRange(state::checkScoringWork) { state.assignment.intValue(mdd.seq[it]) }
            if (range != null) {
                val costDomain = state.rootDomains[mdd.cost]
                for (bound in setOf(range.wideMin, range.wideMax)) {
                    val value = if (bound.fitsLong()) bound.toLongExact() else continue
                    if (value in costDomain) sink.addChannelingIntSet(state, mdd.cost, value)
                }
                return
            }
        }
        if (mdd.seq.isEmpty()) return
        val path = IntArray(n + 1)
        path[0] = mdd.initial
        for (i in 0 until n) {
            val record = recordOf(i, path[i], state.assignment.intValue(mdd.seq[i]), state::checkScoringWork)
            if (record < 0) {
                proposeAlternatives(state, sink, i, path[i]) { true }
                return
            }
            path[i + 1] = mdd.transitions[record + 2].toInt()
        }
        val last = n - 1
        proposeAlternatives(state, sink, last, path[last]) { dst -> mdd.accepting.any { it == dst } }
    }

    // Offers every other symbol of [layer] on a record from [from] to a state [admits] accepts.
    private inline fun proposeAlternatives(
        state: LocalSearchState,
        sink: MoveSink,
        layer: Int,
        from: Int,
        admits: (Int) -> Boolean,
    ) {
        val variable = mdd.seq[layer]
        val symbol = state.assignment.intValue(variable)
        val domain = state.rootDomains[variable]
        mdd.forEachRecord(layer) { record ->
            state.checkScoringWork()
            if (mdd.transitions[record].toInt() == from && admits(mdd.transitions[record + 2].toInt())) {
                val alternative = pickAlternativeInRange(
                    domain, mdd.transitions[record + 1], mdd.recordSymbolHi(record), symbol,
                )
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
        val path = IntArray(n + 1)
        path[0] = mdd.initial
        for (i in 0 until n) {
            val record = recordOf(i, path[i], state.assignment.intValue(mdd.seq[i]), state::checkScoringWork)
            if (record < 0) return
            path[i + 1] = mdd.transitions[record + 2].toInt()
        }
        if (mdd.accepting.none { it == path[n] }) return
        attemptMoves(AUTOMATON_STRUCTURED_MOVE_CAP, AUTOMATON_MOVE_ATTEMPT_STRIDE) {
            val i = state.rng.nextInt(n)
            val cur = state.assignment.intValue(mdd.seq[i])
            val from = path[i]
            val to = path[i + 1]
            val record = if (mdd.recordStride < 4) -1 else recordOf(i, from, cur, state::checkScoringWork)
            val curWeight = if (record < 0) 0L else mdd.transitions[record + 3]
            val d = state.rootDomains[mdd.seq[i]]
            var pick = 0L
            var hasPick = false
            var seen = 0
            mdd.forEachRecord(i) { p ->
                state.checkScoringWork()
                val sameCost = mdd.recordStride < 4 || mdd.transitions[p + 3] == curWeight
                if (mdd.transitions[p].toInt() == from && mdd.transitions[p + 2].toInt() == to && sameCost) {
                    val alt = pickAlternativeInRange(d, mdd.transitions[p + 1], mdd.recordSymbolHi(p), cur)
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
            sink.addChannelingIntSet(state, mdd.seq[i], pick)
            true
        }
    }
}

// No distance is negative.
private const val WIDE_PATH_WEIGHT: Long = -1L

// Kept so a single-symbol move recombines one layer in O(Q·Σ) instead of resweeping the DP.
// `forward(i)(q)`: min symbol changes over layers `0 until i` to reach `q` from `initial`.
// `backward(i)(q)`: min symbol changes over layers `i until n` to drive `q` to an accepting state.
private class MddLsState(val forward: Array<IntArray>, val backward: Array<IntArray>) {
    val scratch = IntArray(forward.maxOf { it.size })
    var distance = 0
    var costRange: PathWeightRange? = null
    var costGap = 0L
}
