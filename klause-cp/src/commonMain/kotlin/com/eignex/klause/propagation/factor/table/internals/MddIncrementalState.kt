package com.eignex.klause.propagation.factor.table.internals

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.table.internals.MDD_MAX_DENSE_SPAN
import com.eignex.klause.factor.table.internals.MDD_MAX_WIDE_GAP_WALK
import com.eignex.klause.factor.table.internals.PathWeightExtrema
import com.eignex.klause.factor.table.internals.WidePathWeightExtrema
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.ExtensionalSupportCounts
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevLongArray
import com.eignex.klause.propagation.deductionReason
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.packed
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.arrays.partitionPoint
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.mergeIntervals
import com.eignex.util.collections.storage.PackedBits
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

// Reversible, delta-driven layered-MDD filtering. Each layer keeps forward and backward reachability; a symbol at
// position i survives iff a forward-reachable state transitions on it to a backward-reachable state. A fire
// recomputes affected layers and backtracking restores changed words. Sweeps visit only edges of reachable states.
@Suppress("LongParameterList", "TooManyFunctions")
@InternalKlauseApi
class MddIncrementalState internal constructor(
    state: PropagationState,
    private val seq: IntArray,
    private val numStatesPerLayer: IntArray,
    private val layerStarts: IntArray,
    private val transitions: LongArray,
    private val initial: Int,
    private val accepting: IntArray,
    private val recordStride: Int,
    private val cost: Int,
    index: MddTransitionIndex? = null,
    private val symbolHi: LongArray? = null,
) {
    private val n = seq.size

    // Each layer's bitset is packed to its own width: middle layers of word MDDs are far wider than the ends, and
    // a uniform width would multiply memory per factor. `layerBase` is each layer's word offset into `fwd`/`bwd`.
    private val layerWords = IntArray(seq.size + 1) { (numStatesPerLayer[it] + 63) ushr 6 }
    private val layerBase = IntArray(seq.size + 2).also { for (i in 0..seq.size) it[i + 1] = it[i] + layerWords[i] }
    private val totalWords = layerBase[seq.size + 1]
    private val w = layerWords.max()

    // Held for the deferred `fwd`/`bwd` construction below; every other reversible cell is built here.
    private val owner = state

    // Built on first real use: a row that only reuses the shared root snapshot never reads them, and they are large
    // on wide diagrams. Single-threaded per `PropagationState`, hence the unsynchronized mode. See `snapshotOnly`.
    private val fwd: RevLongArray by lazy(LazyThreadSafetyMode.NONE) { RevLongArray(owner, totalWords) }
    private val bwd: RevLongArray by lazy(LazyThreadSafetyMode.NONE) { RevLongArray(owner, totalWords) }

    private val valid = RevInt(state, 0)

    fun invalidate() {
        valid.set(0)
    }

    // 1 while this factor's reachability is exactly the shared root snapshot and `fwd`/`bwd` hold nothing of its
    // own. Reversible, so a backtrack past the fill restores 1 and the stale bitsets are re-seeded before use.
    private val snapshotOnly = RevInt(state, 0)

    // Shared across factors over one diagram when the caller passes one in.
    private val idx = index ?: MddTransitionIndex.build(
        transitions, layerStarts, numStatesPerLayer, recordStride, symbolHi,
    )
    private val fwdHead = idx.fwdHead
    private val fwdPtr = idx.fwdPtr
    private val bwdHead = idx.bwdHead
    private val bwdSrc = idx.bwdSrc
    private val bwdSym = idx.bwdSym
    private val bwdSymHi = idx.bwdSymHi

    // Dense survivor bitsets and root snapshots require an alphabet that fits within MDD_MAX_DENSE_SPAN.
    private val minSym = idx.minSym
    private val maxSym = idx.maxSym
    private val denseAlphabet = idx.hasDenseAlphabet
    private val denseSpan = idx.denseSpan
    private val symWords = if (denseAlphabet) (denseSpan + 63) ushr 6 else 0

    private fun recordHi(p: Int): Long = symbolHi?.get(p / recordStride) ?: transitions[p + 1]

    private fun edgeMatches(d: IntDomain, lo: Long, hi: Long): Boolean =
        if (lo == hi) lo in d else d.overlapsRange(lo, hi)

    private fun testBit(rev: RevLongArray, layer: Int, s: Int): Boolean =
        (rev[layerBase[layer] + (s ushr 6)] and (1L shl (s and 63))) != 0L

    private inline fun forEachState(rev: RevLongArray, layer: Int, cap: Int, action: (Int) -> Unit) {
        val base = layerBase[layer]
        for (k in 0 until layerWords[layer]) {
            owner.checkFiniteWork()
            var word = rev[base + k]
            while (word != 0L) {
                owner.checkFiniteWork()
                val s = (k shl 6) + word.countTrailingZeroBits()
                if (s < cap) action(s)
                word = word and (word - 1)
            }
        }
    }

    // Visits the transition record and target state of every edge out of `src` in `layer`, charging one step per edge.
    private inline fun forEachEdge(layer: Int, src: Int, action: (Int, Int) -> Unit) {
        val head = fwdHead[layer]
        val ptr = fwdPtr[layer]
        val numN = numStatesPerLayer[layer + 1]
        for (k in head[src] until head[src + 1]) {
            owner.checkFiniteWork()
            val p = ptr[k]
            val dst = transitions[p + 2].toInt()
            if (dst in 0 until numN) action(p, dst)
        }
    }

    private fun layerEmpty(rev: RevLongArray, layer: Int): Boolean {
        val base = layerBase[layer]
        for (k in 0 until layerWords[layer]) if (rev[base + k] != 0L) return false
        return true
    }

    private fun writeLayer(rev: RevLongArray, layer: Int, tmp: LongArray): Boolean {
        val base = layerBase[layer]
        var changed = false
        for (k in 0 until layerWords[layer]) {
            owner.checkFiniteWork()
            if (rev[base + k] != tmp[k]) {
                rev[base + k] = tmp[k]
                changed = true
            }
        }
        return changed
    }

    // fwd(i+1) = { dst : (src,[lo,hi],dst) ∈ layer i, src ∈ fwd(i), [lo,hi] ∩ domain(seq(i)) ≠ ∅ }
    private fun recomputeForward(state: PropagationState, i: Int, scratch: LongArray): Boolean {
        scratch.fill(0L)
        val d = state.intDomains[seq[i]]
        forEachState(fwd, i, numStatesPerLayer[i]) { src ->
            forEachEdge(i, src) { p, dst ->
                val bit = 1L shl (dst and 63)
                if ((scratch[dst ushr 6] and bit) == 0L && edgeMatches(d, transitions[p + 1], recordHi(p))) {
                    scratch[dst ushr 6] = scratch[dst ushr 6] or bit
                }
            }
        }
        return writeLayer(fwd, i + 1, scratch)
    }

    // bwd(i) = { src ∈ fwd(i) : (src,[lo,hi],dst) ∈ layer i, dst ∈ bwd(i+1), [lo,hi] ∩ domain(seq(i)) ≠ ∅ }
    // One edge keeps a state, so each forward state is scanned only up to its first support.
    private fun recomputeBackward(state: PropagationState, i: Int, scratch: LongArray): Boolean {
        scratch.fill(0L)
        val d = state.intDomains[seq[i]]
        forEachState(fwd, i, numStatesPerLayer[i]) { src ->
            if (reachesAcceptance(d, i, src)) scratch[src ushr 6] = scratch[src ushr 6] or (1L shl (src and 63))
        }
        return writeLayer(bwd, i, scratch)
    }

    private fun reachesAcceptance(d: IntDomain, i: Int, src: Int): Boolean {
        forEachEdge(i, src) { p, dst ->
            if (testBit(bwd, i + 1, dst) && edgeMatches(d, transitions[p + 1], recordHi(p))) return true
        }
        return false
    }

    // The same layer, recording into `survives` the symbols that keep position `i` alive. Those are exactly the
    // edges this scan keeps, so the diagram needs no third scan for pruning. `survives` is indexed by
    // `sym - minSym`, so it can seed the shared root snapshot, and must be pre-zeroed.
    private fun recomputeBackwardSurvivors(
        state: PropagationState,
        i: Int,
        scratch: LongArray,
        survives: LongArray,
    ): Boolean {
        scratch.fill(0L)
        val d = state.intDomains[seq[i]]
        val numI = numStatesPerLayer[i]
        val head = bwdHead[i]
        val srcs = bwdSrc[i]
        val syms = bwdSym[i]
        val symsHi = bwdSymHi?.get(i)
        forEachState(bwd, i + 1, numStatesPerLayer[i + 1]) { dst ->
            var k = head[dst]
            val e = head[dst + 1]
            while (k < e) {
                owner.checkFiniteWork()
                val src = srcs[k]
                val lo = syms[k]
                val hi = symsHi?.get(k) ?: lo
                if (src in 0 until numI && testBit(fwd, i, src) && edgeMatches(d, lo, hi)) {
                    scratch[src ushr 6] = scratch[src ushr 6] or (1L shl (src and 63))
                    PackedBits.fillRange(survives, (lo - minSym).toInt(), (hi - minSym).toInt() + 1) {
                        owner.checkFiniteWork()
                    }
                }
                k++
            }
        }
        return writeLayer(bwd, i, scratch)
    }

    // Full alphabets make reachability purely structural, so it can be shared through the root snapshot.
    private fun domainsCoverAlphabet(state: PropagationState): Boolean {
        if (!denseAlphabet) return false
        for (i in 0 until n) {
            owner.checkFiniteWork()
            val d = state.intDomains[seq[i]]
            if (d.min > minSym || d.max < maxSym) return false
            if (d.holeCount == 0L) continue
            if (minSym !in d || maxSym !in d) return false
            if (d.withMinAtLeast(minSym).withMaxAtMost(maxSym).holeCount != 0L) return false
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun pruneFromBitset(
        state: PropagationState,
        i: Int,
        base: Long,
        survives: LongArray,
        ant: IntArray?,
    ): Boolean {
        val v = seq[i]
        val firstSet = firstSetBit(state, survives, survives.size)
        if (firstSet < 0) return false
        val lastSet = lastSetBit(state, survives, survives.size)
        if (!tightenTo(state, i, base + firstSet, base + lastSet, ant)) return false
        val d = state.intDomains[v]
        val span = d.spanOrNull() ?: return true
        val toRemove = LongArrayList()
        span.forEachValue { s ->
            owner.checkFiniteWork()
            val off = (s - base).toInt()
            if (((survives[off ushr 6] ushr (off and 63)) and 1L) == 0L) toRemove.add(s)
        }
        for (k in 0 until toRemove.size) {
            owner.checkFiniteWork()
            val s = toRemove[k]
            if (!state.excludeIntValue(v, s, reason(state, PRUNE, i, ant, s))) return false
        }
        return true
    }

    // bwd(n) = accepting ∩ fwd(n)
    private fun recomputeAcceptLayer(scratch: LongArray): Boolean {
        scratch.fill(0L)
        val numN = numStatesPerLayer[n]
        for (s in accepting) {
            owner.checkFiniteWork()
            if (s in 0 until numN && testBit(fwd, n, s)) scratch[s ushr 6] = scratch[s ushr 6] or (1L shl (s and 63))
        }
        return writeLayer(bwd, n, scratch)
    }

    private fun anyAcceptingForward(): Boolean {
        val numN = numStatesPerLayer[n]
        for (s in accepting) if (s in 0 until numN && testBit(fwd, n, s)) return true
        return false
    }

    private fun prune(state: PropagationState, lo: Int, hi: Int, ant: IntArray?): Boolean {
        for (i in lo..hi) {
            owner.checkFiniteWork()
            val d = state.intDomains[seq[i]]
            val domSpanU = (d.max - d.min).toULong()
            if (domSpanU < MDD_MAX_DENSE_SPAN.toULong()) {
                if (!pruneDenseLayer(state, i, d, (domSpanU + 1UL).toInt(), ant)) return false
            } else {
                if (!pruneWideLayer(state, i, d, ant)) return false
            }
        }
        return true
    }

    // Visits the clipped domain interval of every edge of layer i on a path from the start to an accepting state.
    // Stops and returns false once `visit` does.
    private inline fun allSupportedIntervals(i: Int, d: IntDomain, visit: (Long, Long) -> Boolean): Boolean {
        forEachState(fwd, i, numStatesPerLayer[i]) { src ->
            forEachEdge(i, src) { p, dst ->
                val lo = transitions[p + 1]
                val hi = recordHi(p)
                if (testBit(bwd, i + 1, dst) && edgeMatches(d, lo, hi) &&
                    !visit(maxOf(lo, d.min), minOf(hi, d.max))
                ) {
                    return false
                }
            }
        }
        return true
    }

    private fun tightenTo(state: PropagationState, i: Int, minSup: Long, maxSup: Long, ant: IntArray?): Boolean {
        val v = seq[i]
        if (minSup > state.intDomains[v].min &&
            !state.tightenIntMin(v, minSup, reason(state, PRUNE_LOWER, i, ant, minSup))
        ) return false
        return maxSup >= state.intDomains[v].max ||
            state.tightenIntMax(v, maxSup, reason(state, PRUNE_UPPER, i, ant, maxSup))
    }

    private fun pruneDenseLayer(
        state: PropagationState,
        i: Int,
        d: IntDomain,
        span: Int,
        ant: IntArray?,
    ): Boolean {
        val survives = LongArray((span + 63) ushr 6)
        // Values no single-symbol edge has supported yet. At zero the layer has nothing to remove.
        var unsupported = span - d.holeCount
        val partial = allSupportedIntervals(i, d) { lo, hi ->
            val first = (lo - d.min).toInt()
            val last = (hi - d.min).toInt()
            if (first == last) {
                val bit = 1L shl (first and 63)
                if ((survives[first ushr 6] and bit) == 0L) {
                    survives[first ushr 6] = survives[first ushr 6] or bit
                    unsupported--
                }
            } else {
                PackedBits.fillRange(survives, first, last + 1) { owner.checkFiniteWork() }
            }
            unsupported != 0L
        }
        return !partial || pruneFromBitset(state, i, d.min, survives, ant)
    }

    // Wide domains avoid allocating span-sized survivor bitsets by merging the surviving clipped intervals.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun pruneWideLayer(state: PropagationState, i: Int, d: IntDomain, ant: IntArray?): Boolean {
        val v = seq[i]
        val rawLo = LongArrayList()
        val rawHi = LongArrayList()
        val partial = allSupportedIntervals(i, d) { lo, hi ->
            rawLo.add(lo)
            rawHi.add(hi)
            lo != d.min || hi != d.max
        }
        if (!partial) return true
        if (rawLo.size == 0) return false
        val survivors = mergeIntervals(rawLo, rawHi) { owner.checkFiniteWork() }
        val mergedLo = survivors.lo
        val mergedHi = survivors.hi
        val minSup = mergedLo[0]
        val maxSup = mergedHi[mergedHi.size - 1]
        if (!tightenTo(state, i, minSup, maxSup, ant)) return false
        if (mergedLo.size == 1) return true
        var walkBudget = MDD_MAX_WIDE_GAP_WALK.toLong()
        var skippedGap = false
        for (g in 0 until mergedLo.size - 1) {
            owner.checkFiniteWork()
            val gapLo = mergedHi[g] + 1L
            val gapHi = mergedLo[g + 1] - 1L
            val gapWidthU = (gapHi - gapLo).toULong()
            if (gapWidthU < walkBudget.toULong()) {
                val live = state.intDomains[v]
                if (!live.overlapsRange(gapLo, gapHi)) continue
                var s = gapLo
                while (true) {
                    owner.checkFiniteWork()
                    walkBudget--
                    if (s in state.intDomains[v] &&
                        !state.excludeIntValue(v, s, reason(state, PRUNE, i, ant, s))
                    ) {
                        return false
                    }
                    if (s == gapHi) break
                    s++
                }
            } else {
                skippedGap = true
            }
        }
        if (skippedGap) {
            val sparse = state.intDomains[v].spanOrNull(MDD_MAX_WIDE_GAP_WALK.toLong())
            if (sparse != null) {
                val toRemove = LongArrayList()
                sparse.forEachValue { s ->
                    owner.checkFiniteWork()
                    if (!survivors.covers(s, s)) toRemove.add(s)
                }
                for (k in 0 until toRemove.size) {
                    owner.checkFiniteWork()
                    val s = toRemove[k]
                    if (!state.excludeIntValue(v, s, reason(state, PRUNE, i, ant, s))) return false
                }
            }
        }
        return true
    }

    // Cost bounds from the min/max weighted path over live transitions, followed by an exact weight check
    // when the word and cost are both fixed and multiple distinct path weights exist.
    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun tightenCost(state: PropagationState, ant: IntArray?): Boolean {
        val weights = PathWeightExtrema(numStatesPerLayer)
        if (initial in 0 until numStatesPerLayer[0]) weights.seed(0, initial)
        forEachLiveEdge(state, { layer, src -> weights.reaches(layer, src) }) { layer, src, weight, dst ->
            if (!weights.extend(layer, src, weight, layer + 1, dst)) return tightenCostBig(state, ant)
        }
        val range = weights.rangeOver(n, accepting) { owner.checkFiniteWork() } ?: return false
        if (!state.tightenIntMin(cost, range.min, reason(state, COST, 1, ant))) return false
        if (!state.tightenIntMax(cost, range.max, reason(state, COST, 0, ant))) return false
        val costDomain = state.intDomains[cost]
        if (range.min < range.max && costDomain.isFixed && allSeqFixed(state)) {
            return canReachExactCost(state, costDomain.min)
        }
        return true
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun tightenCostBig(state: PropagationState, ant: IntArray?): Boolean {
        val weights = WidePathWeightExtrema(numStatesPerLayer)
        if (initial in 0 until numStatesPerLayer[0]) weights.seed(0, initial)
        forEachLiveEdge(state, { layer, src -> weights.reaches(layer, src) }) { layer, src, weight, dst ->
            weights.extend(layer, src, weight, layer + 1, dst)
        }
        val range = weights.rangeOver(n, accepting) { owner.checkFiniteWork() } ?: return false
        if (range.min > BIG_LONG_MAX || range.max < BIG_LONG_MIN) return false
        if (range.min >= BIG_LONG_MIN &&
            !state.tightenIntMin(cost, range.min.toLongExact(), reason(state, COST, 1, ant))
        ) return false
        if (range.max <= BIG_LONG_MAX &&
            !state.tightenIntMax(cost, range.max.toLongExact(), reason(state, COST, 0, ant))
        ) return false
        val costDomain = state.intDomains[cost]
        if (range.min < range.max && costDomain.isFixed && allSeqFixed(state)) {
            return canReachExactCostBig(state, bigIntOf(costDomain.min))
        }
        return true
    }

    private fun allSeqFixed(state: PropagationState): Boolean {
        for (i in 0 until n) if (!state.intDomains[seq[i]].isFixed) return false
        return true
    }

    // Visits the edges on a path from the start to an accepting state, layer by layer, out of the states [reached]
    // accepts.
    private inline fun forEachLiveEdge(
        state: PropagationState,
        reached: (layer: Int, src: Int) -> Boolean,
        visit: (layer: Int, src: Int, weight: Long, dst: Int) -> Unit,
    ) {
        for (i in 0 until n) {
            owner.checkFiniteWork()
            val d = state.intDomains[seq[i]]
            forEachState(fwd, i, numStatesPerLayer[i]) { src ->
                if (!reached(i, src)) return@forEachState
                forEachEdge(i, src) { p, dst ->
                    if (testBit(fwd, i + 1, dst) && testBit(bwd, i + 1, dst) &&
                        edgeMatches(d, transitions[p + 1], recordHi(p))
                    ) {
                        visit(i, src, transitions[p + 3], dst)
                    }
                }
            }
        }
    }

    // Visits the edges the fixed word takes, from the last layer to the first.
    private inline fun forEachWordEdgeBackward(
        state: PropagationState,
        visit: (layer: Int, src: Int, weight: Long, dst: Int) -> Unit,
    ) {
        for (i in n - 1 downTo 0) {
            owner.checkFiniteWork()
            val sym = state.intDomains[seq[i]].min
            forEachState(fwd, i, numStatesPerLayer[i]) { src ->
                forEachEdge(i, src) { p, dst ->
                    if (sym in transitions[p + 1]..recordHi(p)) visit(i, src, transitions[p + 3], dst)
                }
            }
        }
    }

    private inline fun forEachLiveAccepting(visit: (Int) -> Unit) {
        for (s in accepting) {
            owner.checkFiniteWork()
            if (s in 0 until numStatesPerLayer[n] && testBit(fwd, n, s)) visit(s)
        }
    }

    // Whether the fixed word carries [target] from the initial state, whose weight set is [start], to an accepting
    // state. [extend] continues a set over one edge.
    private inline fun <reified S : Any> wordCarries(
        state: PropagationState,
        start: S,
        extend: (weights: S, weight: Long, layer: Int, dst: Int, next: Array<S?>) -> Unit,
        holdsTarget: (S) -> Boolean,
    ): Boolean {
        var current = arrayOfNulls<S>(numStatesPerLayer[0])
        current[initial] = start
        for (i in 0 until n) {
            owner.checkFiniteWork()
            val sym = state.intDomains[seq[i]].min
            val next = arrayOfNulls<S>(numStatesPerLayer[i + 1])
            for (src in current.indices) {
                val weights = current[src] ?: continue
                forEachEdge(i, src) { p, dst ->
                    if (sym in transitions[p + 1]..recordHi(p)) extend(weights, transitions[p + 3], i + 1, dst, next)
                }
            }
            current = next
        }
        for (s in accepting) {
            owner.checkFiniteWork()
            val weights = (if (s in current.indices) current[s] else null) ?: continue
            if (holdsTarget(weights)) return true
        }
        return false
    }

    // Exact path-sum reachability for a fixed word and fixed target cost, pruned by suffix extrema.
    @Suppress("ReturnCount")
    private fun canReachExactCost(state: PropagationState, target: Long): Boolean {
        val suffix = PathWeightExtrema(numStatesPerLayer)
        forEachLiveAccepting { suffix.seed(n, it) }
        forEachWordEdgeBackward(state) { layer, src, weight, dst ->
            if (suffix.reaches(layer + 1, dst) && !suffix.extend(layer + 1, dst, weight, layer, src)) {
                return canReachExactCostBig(state, bigIntOf(target))
            }
        }
        if (initial !in 0 until numStatesPerLayer[0] || !suffix.reaches(0, initial)) return false
        if (target !in suffix.min(0, initial)..suffix.max(0, initial)) return false
        return wordCarries(
            state,
            LongHashSet().apply { add(0L) },
            extend = { weights, weight, layer, dst, next ->
                if (suffix.reaches(layer, dst)) {
                    weights.forEach { w ->
                        owner.checkFiniteWork()
                        val nw = addExactOrNull(w, weight)
                        val lo = if (nw == null) null else addExactOrNull(nw, suffix.min(layer, dst))
                        val hi = if (nw == null) null else addExactOrNull(nw, suffix.max(layer, dst))
                        if (nw == null || lo == null || hi == null) {
                            return canReachExactCostBig(state, bigIntOf(target))
                        }
                        if (target in lo..hi) {
                            val bucket = next[dst] ?: LongHashSet().also { next[dst] = it }
                            bucket.add(nw)
                        }
                    }
                }
            },
            holdsTarget = { it.contains(target) },
        )
    }

    @Suppress("ReturnCount")
    private fun canReachExactCostBig(state: PropagationState, target: BigInt): Boolean {
        val suffix = WidePathWeightExtrema(numStatesPerLayer)
        forEachLiveAccepting { suffix.seed(n, it) }
        forEachWordEdgeBackward(state) { layer, src, weight, dst ->
            if (suffix.reaches(layer + 1, dst)) suffix.extend(layer + 1, dst, weight, layer, src)
        }
        if (initial !in 0 until numStatesPerLayer[0] || !suffix.reaches(0, initial)) return false
        if (target < suffix.min(0, initial) || target > suffix.max(0, initial)) return false
        return wordCarries(
            state,
            hashSetOf(BIG_ZERO),
            extend = { weights, weight, layer, dst, next ->
                if (suffix.reaches(layer, dst)) {
                    val wide = bigIntOf(weight)
                    for (w in weights) {
                        owner.checkFiniteWork()
                        val nw = w + wide
                        if (nw + suffix.min(layer, dst) <= target && target <= nw + suffix.max(layer, dst)) {
                            val bucket = next[dst] ?: HashSet<BigInt>().also { next[dst] = it }
                            bucket.add(nw)
                        }
                    }
                }
            },
            holdsTarget = { it.contains(target) },
        )
    }

    // A pruned position's reason, or the cost bound's (argument 1 for the lower bound), recorded lazily.
    private fun reason(
        state: PropagationState,
        kind: Int,
        arg: Int,
        coarse: IntArray?,
        value: Long? = null,
    ): IntArray? =
        state.deductionReason({ if (value == null) intArrayOf(kind, arg) else packed(kind, arg, value) }) { coarse }

    private var pathWeights: MddPathWeights? = null
    private var pathWeightsAttempted = false

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    internal fun supportCounts(variable: Int, values: LongArray, visit: () -> Boolean): ExtensionalSupportCounts? {
        if (valid.value == 0) return null
        var pos = -1
        for (i in seq.indices) {
            if (!visit()) return null
            if (seq[i] == variable) {
                pos = i
                break
            }
        }
        if (pos < 0) return null
        if (!pathWeightsAttempted && cost < 0) {
            pathWeights = MddPathWeights.build(
                owner, seq, numStatesPerLayer, transitions, idx, initial, accepting, visit,
            )
            pathWeightsAttempted = true
        }
        pathWeights?.supportCounts(owner, pos, values, visit)?.let { return it }
        val snapshot = if (snapshotOnly.value == 1) idx.rootSnapshot ?: return null else null
        val counts = IntArray(values.size)
        val domain = owner.intDomains[seq[pos]]
        val head = fwdHead[pos]
        val ptr = fwdPtr[pos]
        var total = 0
        for (k in 0 until layerWords[pos]) {
            if (!visit()) return null
            var word = if (snapshot == null) fwd[layerBase[pos] + k] else snapshot.fwd[layerBase[pos] + k]
            while (word != 0L) {
                val src = (k shl 6) + word.countTrailingZeroBits()
                word = word and (word - 1)
                if (src >= numStatesPerLayer[pos]) continue
                for (edge in head[src] until head[src + 1]) {
                    if (!visit()) return null
                    val p = ptr[edge]
                    val lo = transitions[p + 1]
                    val hi = recordHi(p)
                    val dst = transitions[p + 2].toInt()
                    if (dst !in 0 until numStatesPerLayer[pos + 1] || !edgeMatches(domain, lo, hi)) continue
                    val slot = layerBase[pos + 1] + (dst ushr 6)
                    val backward = if (snapshot == null) bwd[slot] else snapshot.bwd[slot]
                    if (backward and (1L shl (dst and 63)) == 0L) continue
                    total++
                    if (lo == hi) {
                        val candidate = values.binarySearchLong(lo)
                        if (candidate >= 0) counts[candidate]++
                    } else {
                        var candidate = partitionPoint(0, values.size) { values[it] < lo }
                        while (candidate < values.size && values[candidate] <= hi) {
                            if (!visit()) return null
                            counts[candidate]++
                            candidate++
                        }
                    }
                }
            }
        }
        return if (total == 0) null else ExtensionalSupportCounts(counts, total)
    }

    fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (initial < 0 || initial >= numStatesPerLayer[0]) return false
        val dirty = state.drainIntEventDirtyVars(factorId)
        if (valid.value == 1 && dirty.isEmpty()) return true
        // With the undo log each deduction's reason is built only if analysis reads it (`MddExplainer`); without
        // one every variable's holes and bounds stand in.
        val ant = if (state.undoLogging) {
            null
        } else {
            collectHoleAndBoundAntecedents(state, if (cost >= 0) seq + intArrayOf(cost) else seq)
        }
        if (valid.value == 0) return rebuild(state, ant)
        // The incremental step rewrites the bitsets, so a factor on the shared snapshot copies it first.
        if (snapshotOnly.value == 1 && !seedFromSnapshot()) return computeReachability(state, ant, snapshot = false)
        return delta(state, dirty, ant)
    }

    private fun rebuild(state: PropagationState, ant: IntArray?): Boolean {
        // Factors over one diagram compute structural reachability once: otherwise every factor repeats the
        // dominant sweep at the root.
        if (domainsCoverAlphabet(state)) {
            idx.rootSnapshot?.let { return applyRootSnapshot(state, it, ant) }
            return computeReachability(state, ant, snapshot = true)
        }
        return computeReachability(state, ant, snapshot = false)
    }

    private fun computeReachability(state: PropagationState, ant: IntArray?, snapshot: Boolean): Boolean {
        val scratch = LongArray(w)
        for (k in 0 until totalWords) {
            owner.checkFiniteWork()
            fwd[k] = 0L
            bwd[k] = 0L
        }
        scratch[initial ushr 6] = 1L shl (initial and 63)
        writeLayer(fwd, 0, scratch)
        for (i in 0 until n) {
            owner.checkFiniteWork()
            if (layerEmpty(fwd, i)) return false
            recomputeForward(state, i, scratch)
        }
        if (!anyAcceptingForward()) return false
        recomputeAcceptLayer(scratch)
        if (denseAlphabet) {
            // Apply exclusions after the fused backward sweep so every layer reads the pre-prune domains.
            val survivors = Array(n) { LongArray(symWords.coerceAtLeast(1)) }
            for (i in n - 1 downTo 0) recomputeBackwardSurvivors(state, i, scratch, survivors[i])
            valid.set(1)
            snapshotOnly.set(0)
            if (snapshot) {
                idx.rootSnapshot = MddRootSnapshot(
                    LongArray(totalWords) { fwd[it] },
                    LongArray(totalWords) { bwd[it] },
                    survivors,
                )
            }
            for (i in 0 until n) if (!pruneFromBitset(state, i, minSym, survivors[i], ant)) return false
        } else {
            for (i in n - 1 downTo 0) recomputeBackward(state, i, scratch)
            valid.set(1)
            snapshotOnly.set(0)
            if (!prune(state, 0, n - 1, ant)) return false
        }
        if (cost >= 0 && !tightenCost(state, ant)) return false
        return true
    }

    private fun applyRootSnapshot(state: PropagationState, snap: MddRootSnapshot, ant: IntArray?): Boolean {
        // The snapshot is this factor's reachability, so `fwd`/`bwd` stay unbuilt until an incremental step needs
        // them. A cost diagram copies now, since its bound reads the forward lattice.
        if (cost >= 0) seedFrom(snap) else snapshotOnly.set(1)
        valid.set(1)
        for (i in 0 until n) if (!pruneFromBitset(state, i, minSym, snap.survivors[i], ant)) return false
        if (cost >= 0 && !tightenCost(state, ant)) return false
        return true
    }

    // False when the snapshot is gone, leaving the caller to recompute.
    private fun seedFromSnapshot(): Boolean {
        val snap = idx.rootSnapshot ?: return false
        seedFrom(snap)
        return true
    }

    private fun seedFrom(snap: MddRootSnapshot) {
        val f = fwd
        val b = bwd
        for (k in 0 until totalWords) {
            owner.checkFiniteWork()
            f[k] = snap.fwd[k]
            b[k] = snap.bwd[k]
        }
        snapshotOnly.set(0)
    }

    private fun delta(state: PropagationState, dirty: IntArray, ant: IntArray?): Boolean {
        var minD = n
        var maxD = -1
        forEachDirtyPosition(state, seq, dirty) { i ->
            if (i < minD) minD = i
            if (i > maxD) maxD = i
        }
        if (maxD >= 0) {
            val scratch = LongArray(w)
            var lastFwdChanged = minD
            var i = minD
            while (i < n) {
                owner.checkFiniteWork()
                if (layerEmpty(fwd, i)) return false
                val ch = recomputeForward(state, i, scratch)
                if (ch) lastFwdChanged = i + 1
                if (i >= maxD && !ch) break
                i++
            }
            if (layerEmpty(fwd, lastFwdChanged) || !anyAcceptingForward()) return false
            var bwdStart = maxOf(maxD, lastFwdChanged)
            var firstBwdChanged = bwdStart
            if (bwdStart == n) {
                if (recomputeAcceptLayer(scratch)) firstBwdChanged = n
                bwdStart = n - 1
            }
            var j = bwdStart
            while (j >= 0) {
                owner.checkFiniteWork()
                val ch = recomputeBackward(state, j, scratch)
                if (ch) firstBwdChanged = j
                if (j <= minD && !ch) break
                j--
            }
            val lo = maxOf(0, minOf(minD, firstBwdChanged - 1))
            val hi = minOf(n - 1, maxOf(maxD, lastFwdChanged))
            if (!prune(state, lo, hi, ant)) return false
        }
        // Cheap relative to the reachability cascade, so cost bounds are recomputed on every change.
        if (cost >= 0 && !tightenCost(state, ant)) return false
        return true
    }

    @InternalKlauseApi
    companion object {
        const val PRUNE = 0
        const val COST = 1
        const val PRUNE_LOWER = 2
        const val PRUNE_UPPER = 3
        private val BIG_LONG_MIN = bigIntOf(Long.MIN_VALUE)
        private val BIG_LONG_MAX = bigIntOf(Long.MAX_VALUE)
    }
}
