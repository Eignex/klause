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

    override fun initializeSteps(state: LocalSearchState, factorId: Int): Sequence<Unit> = sequence {
        val n = seq.size
        fun unreached() = Array(n + 1) { layer -> IntArray(numStatesPerLayer[layer]) { n + 1 } }
        val st = MddLsState(forward = unreached(), backward = unreached())
        if (initial < st.forward[0].size) st.forward[0][initial] = 0
        for (s in accepting) if (s < st.backward[n].size) st.backward[n][s] = 0
        for (layer in 0 until n) {
            for (step in updateLayerSteps(state, st, layer, forward = true)) if (step == null) yield(Unit)
        }
        for (layer in n - 1 downTo 0) {
            for (step in updateLayerSteps(state, st, layer, forward = false)) if (step == null) yield(Unit)
        }
        var best = n + 1
        for (position in accepting.indices) {
            val q = accepting[position]
            if (q < st.forward[n].size) best = minOf(best, st.forward[n][q])
            if (position % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(Unit)
        }
        st.distance = best
        refreshCostRangeSteps(state, st)
        refreshCostGapSteps(state, st)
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
            positionsByVar[intVar] == null -> if (intVar == cost) {
                cachedCostGap(state, st, intVar, newValue)
            } else {
                st.costGap
            }
            else -> costGap(state, intVar, newValue)
        }
        val degree = saturatedAdd(newDist.toLong(), gap)
        return compressViolation(degree, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        if (state.assignment.intValue(intVar) == oldValue) return 0
        val before = state.factorDegree[factorId]
        val st = state.refPayload[factorId] as MddLsState
        val positions = positionsByVar[intVar]
        if (positions != null) {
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
            st.costRange = currentCostRange(state, st.distance)
            st.costGap = currentCostGap(state, st)
        } else if (intVar == cost) {
            st.costGap = currentCostGap(state, st)
        }
        return violationDegree(state, factorId) - before
    }

    private fun currentCostRange(state: LocalSearchState, distance: Int): AcceptedCostRange? =
        if (cost < 0 || distance != 0) null else acceptedCostRange({}) { state.assignment.intValue(seq[it]) }

    private fun currentCostGap(state: LocalSearchState, st: MddLsState): Long {
        if (cost < 0 || st.distance != 0) return 0L
        val range = st.costRange ?: return 0L
        return costGapFromRange(range, state.assignment.intValue(cost), {}) { state.assignment.intValue(seq[it]) }
    }

    private fun cachedCostGap(state: LocalSearchState, st: MddLsState, intVar: Int, newValue: Long): Long {
        val range = st.costRange ?: return 0L
        val value = if (intVar == cost) newValue else state.assignment.intValue(cost)
        return costGapFromRange(range, value, state::checkScoringWork) { state.assignment.intValue(seq[it]) }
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    override fun applyIntSetSteps(
        state: LocalSearchState,
        factorId: Int,
        intVar: Int,
        oldValue: Long,
    ): Sequence<Unit> = sequence {
        if (state.assignment.intValue(intVar) == oldValue) return@sequence
        val positions = positionsByVar[intVar]
        if (positions == null && intVar != cost) return@sequence
        val st = state.refPayload[factorId] as MddLsState
        if (positions != null) {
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
            refreshCostRangeSteps(state, st)
        }
        refreshCostGapSteps(state, st)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private suspend fun SequenceScope<Unit>.refreshCostRangeSteps(state: LocalSearchState, st: MddLsState) {
        st.costRange = null
        if (cost < 0 || st.distance != 0) return
        var work = 0
        val reached = Array(seq.size + 1) { BooleanArray(numStatesPerLayer[it]) }
        val minCost = Array(seq.size + 1) { LongArray(numStatesPerLayer[it]) }
        val maxCost = Array(seq.size + 1) { LongArray(numStatesPerLayer[it]) }
        var overflow = false
        if (initial in 0 until numStatesPerLayer[0]) reached[0][initial] = true
        for (layer in seq.indices) {
            if (overflow) break
            val sym = state.assignment.intValue(seq[layer])
            val numN = numStatesPerLayer[layer + 1]
            var record = layerStarts[layer]
            val end = layerStarts[layer + 1]
            while (record < end) {
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                if (from in reached[layer].indices && reached[layer][from] && to in 0 until numN &&
                    recordMatches(record, sym)
                ) {
                    val w = if (recordStride == 4) transitions[record + 3] else 0L
                    val nm = addExactOrNull(minCost[layer][from], w)
                    val nM = addExactOrNull(maxCost[layer][from], w)
                    if (nm == null || nM == null) {
                        overflow = true
                        break
                    }
                    if (!reached[layer + 1][to]) {
                        reached[layer + 1][to] = true
                        minCost[layer + 1][to] = nm
                        maxCost[layer + 1][to] = nM
                    } else {
                        if (nm < minCost[layer + 1][to]) minCost[layer + 1][to] = nm
                        if (nM > maxCost[layer + 1][to]) maxCost[layer + 1][to] = nM
                    }
                }
                record += recordStride
            }
        }
        if (overflow) {
            refreshCostRangeBigSteps(state, st)
            return
        }
        var hasAccept = false
        var lo = 0L
        var hi = 0L
        for (position in accepting.indices) {
            val q = accepting[position]
            if (q in reached[seq.size].indices && reached[seq.size][q]) {
                if (!hasAccept) {
                    hasAccept = true
                    lo = minCost[seq.size][q]
                    hi = maxCost[seq.size][q]
                } else {
                    if (minCost[seq.size][q] < lo) lo = minCost[seq.size][q]
                    if (maxCost[seq.size][q] > hi) hi = maxCost[seq.size][q]
                }
            }
            if (position % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(Unit)
        }
        if (hasAccept) st.costRange = AcceptedCostRange.LongRange(lo, hi)
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private suspend fun SequenceScope<Unit>.refreshCostRangeBigSteps(state: LocalSearchState, st: MddLsState) {
        val n = seq.size
        var work = 0
        val minCost = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        val maxCost = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        if (initial in 0 until numStatesPerLayer[0]) {
            minCost[0][initial] = BIG_ZERO
            maxCost[0][initial] = BIG_ZERO
        }
        for (layer in 0 until n) {
            val sym = state.assignment.intValue(seq[layer])
            val numN = numStatesPerLayer[layer + 1]
            var record = layerStarts[layer]
            val end = layerStarts[layer + 1]
            while (record < end) {
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                if (from in minCost[layer].indices && to in 0 until numN && recordMatches(record, sym)) {
                    val srcMin = minCost[layer][from]
                    if (srcMin != null) {
                        val srcMax = requireNotNull(maxCost[layer][from])
                        val bw = bigIntOf(if (recordStride == 4) transitions[record + 3] else 0L)
                        val nm = srcMin + bw
                        val nM = srcMax + bw
                        val prevMin = minCost[layer + 1][to]
                        if (prevMin == null || nm < prevMin) minCost[layer + 1][to] = nm
                        val prevMax = maxCost[layer + 1][to]
                        if (prevMax == null || nM > prevMax) maxCost[layer + 1][to] = nM
                    }
                }
                record += recordStride
            }
        }
        var bestLo: BigInt? = null
        var bestHi: BigInt? = null
        for (position in accepting.indices) {
            val q = accepting[position]
            if (q in minCost[n].indices) {
                val lo = minCost[n][q]
                if (lo != null) {
                    val hi = requireNotNull(maxCost[n][q])
                    if (bestLo == null || lo < bestLo) bestLo = lo
                    if (bestHi == null || hi > bestHi) bestHi = hi
                }
            }
            if (position % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(Unit)
        }
        if (bestLo != null && bestHi != null) st.costRange = AcceptedCostRange.BigRange(bestLo, bestHi)
    }

    private suspend fun SequenceScope<Unit>.refreshCostGapSteps(state: LocalSearchState, st: MddLsState) {
        if (cost < 0 || st.distance != 0) {
            st.costGap = 0L
            return
        }
        val range = st.costRange
        if (range == null) {
            st.costGap = 0L
            return
        }
        val value = state.assignment.intValue(cost)
        when (range) {
            is AcceptedCostRange.LongRange -> when {
                range.min == range.max || value <= range.min -> st.costGap = saturatedDistance(value, range.min)
                value >= range.max -> st.costGap = saturatedDistance(value, range.max)
                else -> closestPathGapLongSteps(state, st, value, range.min, range.max)
            }
            is AcceptedCostRange.BigRange -> {
                val cBig = bigIntOf(value)
                when {
                    range.min == range.max || cBig <= range.min -> st.costGap = bigDistanceSaturated(cBig, range.min)
                    cBig >= range.max -> st.costGap = bigDistanceSaturated(cBig, range.max)
                    else -> closestPathGapBigSteps(state, st, cBig, range.min, range.max)
                }
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<Unit>.closestPathGapLongSteps(
        state: LocalSearchState,
        st: MddLsState,
        target: Long,
        minW: Long,
        maxW: Long,
    ) {
        val n = seq.size
        var work = 0
        val bwdReached = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        val minTo = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        val maxTo = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        for (s in accepting) {
            if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                yield(Unit)
                work = 0
            }
            if (s in 0 until numStatesPerLayer[n]) bwdReached[n][s] = true
        }
        for (i in n - 1 downTo 0) {
            val sym = state.assignment.intValue(seq[i])
            val numN = numStatesPerLayer[i + 1]
            var record = layerStarts[i]
            val end = layerStarts[i + 1]
            while (record < end) {
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                if (from in bwdReached[i].indices && to in 0 until numN && bwdReached[i + 1][to] &&
                    recordMatches(record, sym)
                ) {
                    val w = if (recordStride == 4) transitions[record + 3] else 0L
                    val nm = addExactOrNull(minTo[i + 1][to], w)
                    val nM = addExactOrNull(maxTo[i + 1][to], w)
                    if (nm == null || nM == null) {
                        closestPathGapBigSteps(state, st, bigIntOf(target), bigIntOf(minW), bigIntOf(maxW))
                        return
                    }
                    if (!bwdReached[i][from]) {
                        bwdReached[i][from] = true
                        minTo[i][from] = nm
                        maxTo[i][from] = nM
                    } else {
                        if (nm < minTo[i][from]) minTo[i][from] = nm
                        if (nM > maxTo[i][from]) maxTo[i][from] = nM
                    }
                }
                record += recordStride
            }
        }
        var best = minOf(saturatedDistance(target, minW), saturatedDistance(target, maxW))
        var current = arrayOfNulls<LongHashSet>(numStatesPerLayer[0])
        if (initial in current.indices && bwdReached[0][initial]) {
            current[initial] = LongHashSet().apply { add(0L) }
        }
        for (i in 0 until n) {
            val sym = state.assignment.intValue(seq[i])
            val numN = numStatesPerLayer[i + 1]
            val next = arrayOfNulls<LongHashSet>(numN)
            var record = layerStarts[i]
            val end = layerStarts[i + 1]
            while (record < end) {
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                val weights = if (from in current.indices) current[from] else null
                if (weights != null && to in 0 until numN && bwdReached[i + 1][to] && recordMatches(record, sym)) {
                    val w = if (recordStride == 4) transitions[record + 3] else 0L
                    val dstMin = minTo[i + 1][to]
                    val dstMax = maxTo[i + 1][to]
                    weights.forEach { prefix ->
                        if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                            yield(Unit)
                            work = 0
                        }
                        val nw = addExactOrNull(prefix, w)
                        val lo = if (nw == null) null else addExactOrNull(nw, dstMin)
                        val hi = if (nw == null) null else addExactOrNull(nw, dstMax)
                        if (nw == null || lo == null || hi == null) {
                            closestPathGapBigSteps(state, st, bigIntOf(target), bigIntOf(minW), bigIntOf(maxW))
                            return
                        }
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
                record += recordStride
            }
            current = next
        }
        for (s in accepting) {
            val weights = (if (s in current.indices) current[s] else null) ?: continue
            weights.forEach { w ->
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val d = saturatedDistance(target, w)
                if (d < best) best = d
            }
        }
        st.costGap = best
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private suspend fun SequenceScope<Unit>.closestPathGapBigSteps(
        state: LocalSearchState,
        st: MddLsState,
        target: BigInt,
        minW: BigInt,
        maxW: BigInt,
    ) {
        val n = seq.size
        var work = 0
        val minTo = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        val maxTo = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        for (s in accepting) {
            if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                yield(Unit)
                work = 0
            }
            if (s in 0 until numStatesPerLayer[n]) {
                minTo[n][s] = BIG_ZERO
                maxTo[n][s] = BIG_ZERO
            }
        }
        for (i in n - 1 downTo 0) {
            val sym = state.assignment.intValue(seq[i])
            val numN = numStatesPerLayer[i + 1]
            var record = layerStarts[i]
            val end = layerStarts[i + 1]
            while (record < end) {
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                if (from in minTo[i].indices && to in 0 until numN && recordMatches(record, sym)) {
                    val dstMin = minTo[i + 1][to]
                    if (dstMin != null) {
                        val dstMax = requireNotNull(maxTo[i + 1][to])
                        val bw = bigIntOf(if (recordStride == 4) transitions[record + 3] else 0L)
                        val nm = dstMin + bw
                        val nM = dstMax + bw
                        val prevMin = minTo[i][from]
                        if (prevMin == null || nm < prevMin) minTo[i][from] = nm
                        val prevMax = maxTo[i][from]
                        if (prevMax == null || nM > prevMax) maxTo[i][from] = nM
                    }
                }
                record += recordStride
            }
        }
        val dMin = (target - minW).abs()
        val dMax = (target - maxW).abs()
        var best = if (dMin < dMax) dMin else dMax
        var current = arrayOfNulls<HashSet<BigInt>>(numStatesPerLayer[0])
        if (initial in current.indices && minTo[0][initial] != null) {
            current[initial] = hashSetOf(BIG_ZERO)
        }
        for (i in 0 until n) {
            val sym = state.assignment.intValue(seq[i])
            val numN = numStatesPerLayer[i + 1]
            val next = arrayOfNulls<HashSet<BigInt>>(numN)
            var record = layerStarts[i]
            val end = layerStarts[i + 1]
            while (record < end) {
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                val weights = if (from in current.indices) current[from] else null
                if (weights != null && to in 0 until numN && recordMatches(record, sym)) {
                    val dstMin = minTo[i + 1][to]
                    if (dstMin != null) {
                        val dstMax = requireNotNull(maxTo[i + 1][to])
                        val bw = bigIntOf(if (recordStride == 4) transitions[record + 3] else 0L)
                        for (prefix in weights) {
                            if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                                yield(Unit)
                                work = 0
                            }
                            val nw = prefix + bw
                            val lo = nw + dstMin
                            val hi = nw + dstMax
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
                }
                record += recordStride
            }
            current = next
        }
        for (s in accepting) {
            val weights = (if (s in current.indices) current[s] else null) ?: continue
            for (w in weights) {
                if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                    yield(Unit)
                    work = 0
                }
                val d = (target - w).abs()
                if (d < best) best = d
            }
        }
        st.costGap = if (best.fitsLong()) best.toLongExact() else Long.MAX_VALUE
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
        saturatedAdd(acceptDistance({}) { state.assignment.intValue(seq[it]) }.toLong(), costGap(state, -1, 0L)),
        state.violationSoftCap,
    )

    // Distance of the cost variable from the closest accepting path's weight; `intVar` -1 means the current
    // assignment. Zero while the word is not accepted, which the accept distance already charges.
    private fun costGap(state: LocalSearchState, intVar: Int, newValue: Long): Long {
        if (cost < 0) return 0L
        val poll: () -> Unit = if (intVar >= 0) state::checkScoringWork else ({})
        val range = acceptedCostRange(poll) { i ->
            if (seq[i] == intVar) newValue else state.assignment.intValue(seq[i])
        } ?: return 0L
        val c = if (intVar == cost) newValue else state.assignment.intValue(cost)
        return costGapFromRange(range, c, poll) { i ->
            if (seq[i] == intVar) newValue else state.assignment.intValue(seq[i])
        }
    }

    private inline fun costGapFromRange(
        range: AcceptedCostRange,
        costValue: Long,
        poll: () -> Unit,
        symbolAt: (Int) -> Long,
    ): Long = when (range) {
        is AcceptedCostRange.LongRange -> when {
            range.min == range.max || costValue <= range.min -> saturatedDistance(costValue, range.min)
            costValue >= range.max -> saturatedDistance(costValue, range.max)
            else -> closestPathGapLong(costValue, range.min, range.max, poll, symbolAt)
        }
        is AcceptedCostRange.BigRange -> {
            val cBig = bigIntOf(costValue)
            when {
                range.min == range.max || cBig <= range.min -> bigDistanceSaturated(cBig, range.min)
                cBig >= range.max -> bigDistanceSaturated(cBig, range.max)
                else -> closestPathGapBig(cBig, range.min, range.max, poll, symbolAt)
            }
        }
    }

    // Min/max accepting path weight over all paths matching `symbolAt`, or null when the word is not accepted.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private inline fun acceptedCostRange(poll: () -> Unit, symbolAt: (Int) -> Long): AcceptedCostRange? {
        val n = seq.size
        val reached = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        val minCost = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        val maxCost = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        if (initial in 0 until numStatesPerLayer[0]) reached[0][initial] = true
        for (i in 0 until n) {
            val sym = symbolAt(i)
            val numN = numStatesPerLayer[i + 1]
            forEachRecord(i) { record ->
                poll()
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                if (from !in reached[i].indices || !reached[i][from] || to !in 0 until numN ||
                    !recordMatches(record, sym)
                ) {
                    return@forEachRecord
                }
                val w = if (recordStride == 4) transitions[record + 3] else 0L
                val nm = addExactOrNull(minCost[i][from], w)
                val nM = addExactOrNull(maxCost[i][from], w)
                if (nm == null || nM == null) return acceptedCostRangeBig(poll, symbolAt)
                if (!reached[i + 1][to]) {
                    reached[i + 1][to] = true
                    minCost[i + 1][to] = nm
                    maxCost[i + 1][to] = nM
                } else {
                    if (nm < minCost[i + 1][to]) minCost[i + 1][to] = nm
                    if (nM > maxCost[i + 1][to]) maxCost[i + 1][to] = nM
                }
            }
        }
        var hasAccept = false
        var bestLo = 0L
        var bestHi = 0L
        for (s in accepting) {
            poll()
            if (s in reached[n].indices && reached[n][s]) {
                if (!hasAccept) {
                    hasAccept = true
                    bestLo = minCost[n][s]
                    bestHi = maxCost[n][s]
                } else {
                    if (minCost[n][s] < bestLo) bestLo = minCost[n][s]
                    if (maxCost[n][s] > bestHi) bestHi = maxCost[n][s]
                }
            }
        }
        return if (hasAccept) AcceptedCostRange.LongRange(bestLo, bestHi) else null
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private inline fun acceptedCostRangeBig(poll: () -> Unit, symbolAt: (Int) -> Long): AcceptedCostRange? {
        val n = seq.size
        val minCost = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        val maxCost = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        if (initial in 0 until numStatesPerLayer[0]) {
            minCost[0][initial] = BIG_ZERO
            maxCost[0][initial] = BIG_ZERO
        }
        for (i in 0 until n) {
            val sym = symbolAt(i)
            val numN = numStatesPerLayer[i + 1]
            forEachRecord(i) { record ->
                poll()
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                if (from !in minCost[i].indices || to !in 0 until numN || !recordMatches(record, sym)) {
                    return@forEachRecord
                }
                val srcMin = minCost[i][from] ?: return@forEachRecord
                val srcMax = requireNotNull(maxCost[i][from])
                val bw = bigIntOf(if (recordStride == 4) transitions[record + 3] else 0L)
                val nm = srcMin + bw
                val nM = srcMax + bw
                val prevMin = minCost[i + 1][to]
                if (prevMin == null || nm < prevMin) minCost[i + 1][to] = nm
                val prevMax = maxCost[i + 1][to]
                if (prevMax == null || nM > prevMax) maxCost[i + 1][to] = nM
            }
        }
        var bestLo: BigInt? = null
        var bestHi: BigInt? = null
        for (s in accepting) {
            poll()
            if (s !in minCost[n].indices) continue
            val lo = minCost[n][s] ?: continue
            val hi = requireNotNull(maxCost[n][s])
            if (bestLo == null || lo < bestLo) bestLo = lo
            if (bestHi == null || hi > bestHi) bestHi = hi
        }
        return if (bestLo != null && bestHi != null) AcceptedCostRange.BigRange(bestLo, bestHi) else null
    }

    // Closest distance from `target` to any accepting path weight matching `symbolAt`, knowing `minW < target < maxW`.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private inline fun closestPathGapLong(
        target: Long,
        minW: Long,
        maxW: Long,
        poll: () -> Unit,
        symbolAt: (Int) -> Long,
    ): Long {
        val n = seq.size
        val bwdReached = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        val minTo = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        val maxTo = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        for (s in accepting) {
            poll()
            if (s in 0 until numStatesPerLayer[n]) bwdReached[n][s] = true
        }
        for (i in n - 1 downTo 0) {
            val sym = symbolAt(i)
            val numN = numStatesPerLayer[i + 1]
            forEachRecord(i) { record ->
                poll()
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                if (from !in bwdReached[i].indices || to !in 0 until numN || !bwdReached[i + 1][to] ||
                    !recordMatches(record, sym)
                ) {
                    return@forEachRecord
                }
                val w = if (recordStride == 4) transitions[record + 3] else 0L
                val nm = addExactOrNull(minTo[i + 1][to], w)
                val nM = addExactOrNull(maxTo[i + 1][to], w)
                if (nm == null || nM == null) {
                    return closestPathGapBig(bigIntOf(target), bigIntOf(minW), bigIntOf(maxW), poll, symbolAt)
                }
                if (!bwdReached[i][from]) {
                    bwdReached[i][from] = true
                    minTo[i][from] = nm
                    maxTo[i][from] = nM
                } else {
                    if (nm < minTo[i][from]) minTo[i][from] = nm
                    if (nM > maxTo[i][from]) maxTo[i][from] = nM
                }
            }
        }
        var best = minOf(saturatedDistance(target, minW), saturatedDistance(target, maxW))
        var current = arrayOfNulls<LongHashSet>(numStatesPerLayer[0])
        if (initial in current.indices && bwdReached[0][initial]) {
            current[initial] = LongHashSet().apply { add(0L) }
        }
        for (i in 0 until n) {
            val sym = symbolAt(i)
            val numN = numStatesPerLayer[i + 1]
            val next = arrayOfNulls<LongHashSet>(numN)
            forEachRecord(i) { record ->
                poll()
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                val weights = if (from in current.indices) current[from] else null
                if (weights == null || to !in 0 until numN || !bwdReached[i + 1][to] || !recordMatches(record, sym)) {
                    return@forEachRecord
                }
                val w = if (recordStride == 4) transitions[record + 3] else 0L
                val dstMin = minTo[i + 1][to]
                val dstMax = maxTo[i + 1][to]
                weights.forEach { prefix ->
                    poll()
                    val nw = addExactOrNull(prefix, w)
                    val lo = if (nw == null) null else addExactOrNull(nw, dstMin)
                    val hi = if (nw == null) null else addExactOrNull(nw, dstMax)
                    if (nw == null || lo == null || hi == null) {
                        return closestPathGapBig(bigIntOf(target), bigIntOf(minW), bigIntOf(maxW), poll, symbolAt)
                    }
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
            current = next
        }
        for (s in accepting) {
            val weights = (if (s in current.indices) current[s] else null) ?: continue
            weights.forEach { w ->
                poll()
                val d = saturatedDistance(target, w)
                if (d < best) best = d
            }
        }
        return best
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private inline fun closestPathGapBig(
        target: BigInt,
        minW: BigInt,
        maxW: BigInt,
        poll: () -> Unit,
        symbolAt: (Int) -> Long,
    ): Long {
        val n = seq.size
        val minTo = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        val maxTo = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        for (s in accepting) {
            poll()
            if (s in 0 until numStatesPerLayer[n]) {
                minTo[n][s] = BIG_ZERO
                maxTo[n][s] = BIG_ZERO
            }
        }
        for (i in n - 1 downTo 0) {
            val sym = symbolAt(i)
            val numN = numStatesPerLayer[i + 1]
            forEachRecord(i) { record ->
                poll()
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                if (from !in minTo[i].indices || to !in 0 until numN || !recordMatches(record, sym)) {
                    return@forEachRecord
                }
                val dstMin = minTo[i + 1][to] ?: return@forEachRecord
                val dstMax = requireNotNull(maxTo[i + 1][to])
                val bw = bigIntOf(if (recordStride == 4) transitions[record + 3] else 0L)
                val nm = dstMin + bw
                val nM = dstMax + bw
                val prevMin = minTo[i][from]
                if (prevMin == null || nm < prevMin) minTo[i][from] = nm
                val prevMax = maxTo[i][from]
                if (prevMax == null || nM > prevMax) maxTo[i][from] = nM
            }
        }
        val dMin = (target - minW).abs()
        val dMax = (target - maxW).abs()
        var best = if (dMin < dMax) dMin else dMax
        var current = arrayOfNulls<HashSet<BigInt>>(numStatesPerLayer[0])
        if (initial in current.indices && minTo[0][initial] != null) {
            current[initial] = hashSetOf(BIG_ZERO)
        }
        for (i in 0 until n) {
            val sym = symbolAt(i)
            val numN = numStatesPerLayer[i + 1]
            val next = arrayOfNulls<HashSet<BigInt>>(numN)
            forEachRecord(i) { record ->
                poll()
                val from = transitions[record].toInt()
                val to = transitions[record + 2].toInt()
                val weights = if (from in current.indices) current[from] else null
                if (weights == null || to !in 0 until numN || !recordMatches(record, sym)) return@forEachRecord
                val dstMin = minTo[i + 1][to] ?: return@forEachRecord
                val dstMax = requireNotNull(maxTo[i + 1][to])
                val bw = bigIntOf(if (recordStride == 4) transitions[record + 3] else 0L)
                for (prefix in weights) {
                    poll()
                    val nw = prefix + bw
                    val lo = nw + dstMin
                    val hi = nw + dstMax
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
            current = next
        }
        for (s in accepting) {
            val weights = (if (s in current.indices) current[s] else null) ?: continue
            for (w in weights) {
                poll()
                val d = (target - w).abs()
                if (d < best) best = d
            }
        }
        return if (best.fitsLong()) best.toLongExact() else Long.MAX_VALUE
    }

    private fun bigDistanceSaturated(a: BigInt, b: BigInt): Long {
        val diff = (a - b).abs()
        return if (diff.fitsLong()) diff.toLongExact() else Long.MAX_VALUE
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
        st.costRange = currentCostRange(state, st.distance)
        st.costGap = currentCostGap(state, st)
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

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        if (cost >= 0) {
            // An accepted word whose cost is off is repaired by setting the cost to an attainable path weight.
            val range = acceptedCostRange(state::checkScoringWork) { state.assignment.intValue(seq[it]) }
            if (range != null) {
                val costDomain = state.rootDomains[cost]
                when (range) {
                    is AcceptedCostRange.LongRange -> {
                        if (range.min in costDomain) sink.addChannelingIntSet(state, cost, range.min)
                        if (range.max != range.min && range.max in costDomain) {
                            sink.addChannelingIntSet(state, cost, range.max)
                        }
                    }
                    is AcceptedCostRange.BigRange -> {
                        if (range.min.fitsLong()) {
                            val lo = range.min.toLongExact()
                            if (lo in costDomain) sink.addChannelingIntSet(state, cost, lo)
                        }
                        if (range.max != range.min && range.max.fitsLong()) {
                            val hi = range.max.toLongExact()
                            if (hi in costDomain) sink.addChannelingIntSet(state, cost, hi)
                        }
                    }
                }
                return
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
            totalWeight = addExactOrNull(totalWeight, fw) ?: return false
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

private sealed class AcceptedCostRange {
    class LongRange(val min: Long, val max: Long) : AcceptedCostRange()
    class BigRange(val min: BigInt, val max: BigInt) : AcceptedCostRange()
}

// Kept so a single-symbol move recombines one layer in O(Q·Σ) instead of resweeping the DP.
// `forward(i)(q)`: min symbol changes over layers `0 until i` to reach `q` from `initial`.
// `backward(i)(q)`: min symbol changes over layers `i until n` to drive `q` to an accepting state.
private class MddLsState(val forward: Array<IntArray>, val backward: Array<IntArray>) {
    val scratch = IntArray(forward.maxOf { it.size })
    var distance = 0
    var costRange: AcceptedCostRange? = null
    var costGap = 0L
}
