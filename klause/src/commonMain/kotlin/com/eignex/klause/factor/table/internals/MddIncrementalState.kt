package com.eignex.klause.factor.table.internals

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.propagation.ExtensionalSupportCounts
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevLongArray
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.lazyReason
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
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
internal class MddIncrementalState(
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
        val numN = numStatesPerLayer[i + 1]
        val head = fwdHead[i]
        val ptr = fwdPtr[i]
        forEachState(fwd, i, numStatesPerLayer[i]) { src ->
            var k = head[src]
            val e = head[src + 1]
            while (k < e) {
                owner.checkFiniteWork()
                val p = ptr[k]
                val lo = transitions[p + 1]
                val hi = recordHi(p)
                val dst = transitions[p + 2].toInt()
                if (dst in 0 until numN && edgeMatches(d, lo, hi)) {
                    scratch[dst ushr 6] = scratch[dst ushr 6] or (1L shl (dst and 63))
                }
                k++
            }
        }
        return writeLayer(fwd, i + 1, scratch)
    }

    // bwd(i) = { src ∈ fwd(i) : (src,[lo,hi],dst) ∈ layer i, dst ∈ bwd(i+1), [lo,hi] ∩ domain(seq(i)) ≠ ∅ }
    // Records into `survives`, when given, the symbols that keep position `i` alive, which are exactly the edges
    // this scan keeps, so the diagram needs no third scan for pruning. `survives` is indexed by `sym - minSym`, so
    // it can seed the shared root snapshot, and must be pre-zeroed.
    private fun recomputeBackward(
        state: PropagationState,
        i: Int,
        scratch: LongArray,
        survives: LongArray? = null,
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
                    if (survives != null) setBitRange(owner, survives, (lo - minSym).toInt(), (hi - minSym).toInt())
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
        var firstSet = -1
        for (k in survives.indices) {
            owner.checkFiniteWork()
            val word = survives[k]
            if (word != 0L) {
                firstSet = (k shl 6) + word.countTrailingZeroBits()
                break
            }
        }
        if (firstSet < 0) return false
        var lastSet = -1
        for (k in survives.indices.reversed()) {
            owner.checkFiniteWork()
            val word = survives[k]
            if (word != 0L) {
                lastSet = (k shl 6) + (63 - word.countLeadingZeroBits())
                break
            }
        }
        val minSup = base + firstSet
        val maxSup = base + lastSet
        if (!tightenTo(state, i, minSup, maxSup, ant)) return false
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
    // Returns false once `visit` does; the remaining states are then only charged.
    private inline fun allSupportedIntervals(i: Int, d: IntDomain, visit: (Long, Long) -> Boolean): Boolean {
        var open = true
        val numN = numStatesPerLayer[i + 1]
        val head = fwdHead[i]
        val ptr = fwdPtr[i]
        forEachState(fwd, i, numStatesPerLayer[i]) { src ->
            if (!open) return@forEachState
            for (k in head[src] until head[src + 1]) {
                owner.checkFiniteWork()
                val p = ptr[k]
                val lo = transitions[p + 1]
                val hi = recordHi(p)
                val dst = transitions[p + 2].toInt()
                if (dst in 0 until numN && testBit(bwd, i + 1, dst) && edgeMatches(d, lo, hi) &&
                    !visit(maxOf(lo, d.min), minOf(hi, d.max))
                ) {
                    open = false
                    return@forEachState
                }
            }
        }
        return open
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
        allSupportedIntervals(i, d) { lo, hi ->
            val first = (lo - d.min).toInt()
            val last = (hi - d.min).toInt()
            if (first == last) {
                survives[first ushr 6] = survives[first ushr 6] or (1L shl (first and 63))
            } else {
                setBitRange(owner, survives, first, last)
            }
            true
        }
        return pruneFromBitset(state, i, d.min, survives, ant)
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
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun tightenCost(state: PropagationState, ant: IntArray?): Boolean {
        val reached = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        val minCost = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        val maxCost = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        if (initial in 0 until numStatesPerLayer[0]) {
            reached[0][initial] = true
        }
        for (i in 0 until n) {
            owner.checkFiniteWork()
            val d = state.intDomains[seq[i]]
            val numN = numStatesPerLayer[i + 1]
            val head = fwdHead[i]
            val ptr = fwdPtr[i]
            forEachState(fwd, i, numStatesPerLayer[i]) { src ->
                if (!reached[i][src]) return@forEachState
                val srcMin = minCost[i][src]
                val srcMax = maxCost[i][src]
                var k = head[src]
                val e = head[src + 1]
                while (k < e) {
                    owner.checkFiniteWork()
                    val p = ptr[k]
                    val lo = transitions[p + 1]
                    val hi = recordHi(p)
                    val dst = transitions[p + 2].toInt()
                    val ww = transitions[p + 3]
                    if (dst in 0 until numN && testBit(fwd, i + 1, dst) && testBit(bwd, i + 1, dst) &&
                        edgeMatches(d, lo, hi)
                    ) {
                        val nm = addExactOrNull(srcMin, ww)
                        val nM = addExactOrNull(srcMax, ww)
                        if (nm == null || nM == null) return tightenCostBig(state, ant)
                        if (!reached[i + 1][dst]) {
                            reached[i + 1][dst] = true
                            minCost[i + 1][dst] = nm
                            maxCost[i + 1][dst] = nM
                        } else {
                            if (nm < minCost[i + 1][dst]) minCost[i + 1][dst] = nm
                            if (nM > maxCost[i + 1][dst]) maxCost[i + 1][dst] = nM
                        }
                    }
                    k++
                }
            }
        }
        var hasAccept = false
        var bestLo = 0L
        var bestHi = 0L
        val numN = numStatesPerLayer[n]
        for (s in accepting) {
            owner.checkFiniteWork()
            if (s in 0 until numN && reached[n][s]) {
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
        if (!hasAccept) return false
        if (!state.tightenIntMin(cost, bestLo, reason(state, COST, 1, ant))) return false
        if (!state.tightenIntMax(cost, bestHi, reason(state, COST, 0, ant))) return false
        val costDomain = state.intDomains[cost]
        if (bestLo < bestHi && costDomain.isFixed && allSeqFixed(state)) {
            return canReachExactCost(state, costDomain.min)
        }
        return true
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun tightenCostBig(state: PropagationState, ant: IntArray?): Boolean {
        val minCost = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        val maxCost = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        if (initial in 0 until numStatesPerLayer[0]) {
            minCost[0][initial] = BIG_ZERO
            maxCost[0][initial] = BIG_ZERO
        }
        for (i in 0 until n) {
            owner.checkFiniteWork()
            val d = state.intDomains[seq[i]]
            val numN = numStatesPerLayer[i + 1]
            val head = fwdHead[i]
            val ptr = fwdPtr[i]
            forEachState(fwd, i, numStatesPerLayer[i]) { src ->
                val srcMin = minCost[i][src] ?: return@forEachState
                val srcMax = requireNotNull(maxCost[i][src])
                var k = head[src]
                val e = head[src + 1]
                while (k < e) {
                    owner.checkFiniteWork()
                    val p = ptr[k]
                    val lo = transitions[p + 1]
                    val hi = recordHi(p)
                    val dst = transitions[p + 2].toInt()
                    if (dst in 0 until numN && testBit(fwd, i + 1, dst) && testBit(bwd, i + 1, dst) &&
                        edgeMatches(d, lo, hi)
                    ) {
                        val bw = bigIntOf(transitions[p + 3])
                        val nm = srcMin + bw
                        val nM = srcMax + bw
                        val prevMin = minCost[i + 1][dst]
                        if (prevMin == null || nm < prevMin) minCost[i + 1][dst] = nm
                        val prevMax = maxCost[i + 1][dst]
                        if (prevMax == null || nM > prevMax) maxCost[i + 1][dst] = nM
                    }
                    k++
                }
            }
        }
        var bestLo: BigInt? = null
        var bestHi: BigInt? = null
        val numN = numStatesPerLayer[n]
        for (s in accepting) {
            owner.checkFiniteWork()
            if (s !in 0 until numN) continue
            val lo = minCost[n][s] ?: continue
            val hi = requireNotNull(maxCost[n][s])
            if (bestLo == null || lo < bestLo) bestLo = lo
            if (bestHi == null || hi > bestHi) bestHi = hi
        }
        if (bestLo == null || bestHi == null) return false
        if (bestLo > BIG_LONG_MAX || bestHi < BIG_LONG_MIN) return false
        if (bestLo >= BIG_LONG_MIN && !state.tightenIntMin(cost, bestLo.toLongExact(), reason(state, COST, 1, ant))) {
            return false
        }
        if (bestHi <= BIG_LONG_MAX && !state.tightenIntMax(cost, bestHi.toLongExact(), reason(state, COST, 0, ant))) {
            return false
        }
        val costDomain = state.intDomains[cost]
        if (bestLo < bestHi && costDomain.isFixed && allSeqFixed(state)) {
            return canReachExactCostBig(state, bigIntOf(costDomain.min))
        }
        return true
    }

    private fun allSeqFixed(state: PropagationState): Boolean {
        for (i in 0 until n) if (!state.intDomains[seq[i]].isFixed) return false
        return true
    }

    // Exact path-sum reachability for a fixed word and fixed target cost, pruned by suffix extrema.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun canReachExactCost(state: PropagationState, target: Long): Boolean {
        val bwdReached = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        val minTo = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        val maxTo = Array(n + 1) { LongArray(numStatesPerLayer[it]) }
        for (s in accepting) {
            owner.checkFiniteWork()
            if (s in 0 until numStatesPerLayer[n] && testBit(fwd, n, s)) bwdReached[n][s] = true
        }
        for (i in n - 1 downTo 0) {
            owner.checkFiniteWork()
            val sym = state.intDomains[seq[i]].min
            val numN = numStatesPerLayer[i + 1]
            val head = fwdHead[i]
            val ptr = fwdPtr[i]
            forEachState(fwd, i, numStatesPerLayer[i]) { src ->
                for (k in head[src] until head[src + 1]) {
                    owner.checkFiniteWork()
                    val p = ptr[k]
                    val dst = transitions[p + 2].toInt()
                    if (dst !in 0 until numN || !bwdReached[i + 1][dst] || sym !in transitions[p + 1]..recordHi(p)) {
                        continue
                    }
                    val ww = transitions[p + 3]
                    val nm = addExactOrNull(minTo[i + 1][dst], ww)
                    val nM = addExactOrNull(maxTo[i + 1][dst], ww)
                    if (nm == null || nM == null) return canReachExactCostBig(state, bigIntOf(target))
                    if (!bwdReached[i][src]) {
                        bwdReached[i][src] = true
                        minTo[i][src] = nm
                        maxTo[i][src] = nM
                    } else {
                        if (nm < minTo[i][src]) minTo[i][src] = nm
                        if (nM > maxTo[i][src]) maxTo[i][src] = nM
                    }
                }
            }
        }
        if (initial !in 0 until numStatesPerLayer[0] || !bwdReached[0][initial]) return false
        if (target < minTo[0][initial] || target > maxTo[0][initial]) return false
        var current = arrayOfNulls<LongHashSet>(numStatesPerLayer[0])
        current[initial] = LongHashSet().apply { add(0L) }
        for (i in 0 until n) {
            owner.checkFiniteWork()
            val sym = state.intDomains[seq[i]].min
            val numN = numStatesPerLayer[i + 1]
            val head = fwdHead[i]
            val ptr = fwdPtr[i]
            val next = arrayOfNulls<LongHashSet>(numN)
            for (src in current.indices) {
                val weights = current[src] ?: continue
                for (k in head[src] until head[src + 1]) {
                    owner.checkFiniteWork()
                    val p = ptr[k]
                    val dst = transitions[p + 2].toInt()
                    if (dst !in 0 until numN || !bwdReached[i + 1][dst] || sym !in transitions[p + 1]..recordHi(p)) {
                        continue
                    }
                    val ww = transitions[p + 3]
                    val dstMin = minTo[i + 1][dst]
                    val dstMax = maxTo[i + 1][dst]
                    weights.forEach { w ->
                        owner.checkFiniteWork()
                        val nw = addExactOrNull(w, ww)
                        val lo = if (nw == null) null else addExactOrNull(nw, dstMin)
                        val hi = if (nw == null) null else addExactOrNull(nw, dstMax)
                        if (nw == null || lo == null || hi == null) {
                            return canReachExactCostBig(state, bigIntOf(target))
                        }
                        if (target in lo..hi) {
                            val bucket = next[dst] ?: LongHashSet().also { next[dst] = it }
                            bucket.add(nw)
                        }
                    }
                }
            }
            current = next
        }
        for (s in accepting) {
            owner.checkFiniteWork()
            if (s in current.indices && current[s]?.contains(target) == true) return true
        }
        return false
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun canReachExactCostBig(state: PropagationState, target: BigInt): Boolean {
        val minTo = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        val maxTo = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
        for (s in accepting) {
            owner.checkFiniteWork()
            if (s in 0 until numStatesPerLayer[n] && testBit(fwd, n, s)) {
                minTo[n][s] = BIG_ZERO
                maxTo[n][s] = BIG_ZERO
            }
        }
        for (i in n - 1 downTo 0) {
            owner.checkFiniteWork()
            val sym = state.intDomains[seq[i]].min
            val numN = numStatesPerLayer[i + 1]
            val head = fwdHead[i]
            val ptr = fwdPtr[i]
            forEachState(fwd, i, numStatesPerLayer[i]) { src ->
                for (k in head[src] until head[src + 1]) {
                    owner.checkFiniteWork()
                    val p = ptr[k]
                    val dst = transitions[p + 2].toInt()
                    if (dst !in 0 until numN || sym !in transitions[p + 1]..recordHi(p)) continue
                    val dstMin = minTo[i + 1][dst] ?: continue
                    val dstMax = requireNotNull(maxTo[i + 1][dst])
                    val bw = bigIntOf(transitions[p + 3])
                    val nm = dstMin + bw
                    val nM = dstMax + bw
                    val prevMin = minTo[i][src]
                    if (prevMin == null || nm < prevMin) minTo[i][src] = nm
                    val prevMax = maxTo[i][src]
                    if (prevMax == null || nM > prevMax) maxTo[i][src] = nM
                }
            }
        }
        if (initial !in 0 until numStatesPerLayer[0]) return false
        val rootMin = minTo[0][initial] ?: return false
        val rootMax = requireNotNull(maxTo[0][initial])
        if (target < rootMin || target > rootMax) return false
        var current = arrayOfNulls<HashSet<BigInt>>(numStatesPerLayer[0])
        current[initial] = hashSetOf(BIG_ZERO)
        for (i in 0 until n) {
            owner.checkFiniteWork()
            val sym = state.intDomains[seq[i]].min
            val numN = numStatesPerLayer[i + 1]
            val head = fwdHead[i]
            val ptr = fwdPtr[i]
            val next = arrayOfNulls<HashSet<BigInt>>(numN)
            for (src in current.indices) {
                val weights = current[src] ?: continue
                for (k in head[src] until head[src + 1]) {
                    owner.checkFiniteWork()
                    val p = ptr[k]
                    val dst = transitions[p + 2].toInt()
                    if (dst !in 0 until numN || sym !in transitions[p + 1]..recordHi(p)) continue
                    val dstMin = minTo[i + 1][dst] ?: continue
                    val dstMax = requireNotNull(maxTo[i + 1][dst])
                    val bw = bigIntOf(transitions[p + 3])
                    for (w in weights) {
                        owner.checkFiniteWork()
                        val nw = w + bw
                        if (nw + dstMin <= target && target <= nw + dstMax) {
                            val bucket = next[dst] ?: HashSet<BigInt>().also { next[dst] = it }
                            bucket.add(nw)
                        }
                    }
                }
            }
            current = next
        }
        for (s in accepting) {
            owner.checkFiniteWork()
            if (s in current.indices && current[s]?.contains(target) == true) return true
        }
        return false
    }

    // A pruned position's reason, or the cost bound's (argument 1 for the lower bound), recorded lazily.
    private fun reason(
        state: PropagationState,
        kind: Int,
        arg: Int,
        coarse: IntArray?,
        value: Long? = null,
    ): IntArray? = when {
        state.currentLevel == 0 -> null
        state.undoLogging -> state.lazyReason(
            if (value == null) intArrayOf(kind, arg) else {
                intArrayOf(kind, arg, (value ushr 32).toInt(), value.toInt())
            },
        )
        else -> coarse
    }

    private var pathWeights: MddPathWeights? = null
    private var pathWeightsAttempted = false

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    fun supportCounts(variable: Int, values: LongArray, visit: () -> Boolean): ExtensionalSupportCounts? {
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
                        var candidate = lowerBound(values, lo)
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

    private fun lowerBound(sorted: LongArray, target: Long): Int {
        var lo = 0
        var hi = sorted.size
        while (lo < hi) {
            val mid = (lo + hi) ushr 1
            if (sorted[mid] < target) lo = mid + 1 else hi = mid
        }
        return lo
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
            for (i in n - 1 downTo 0) recomputeBackward(state, i, scratch, survivors[i])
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
        for (i in seq.indices) {
            owner.checkFiniteWork()
            val v = seq[i]
            for (d in dirty) {
                owner.checkFiniteWork()
                if (d == v) {
                    if (i < minD) minD = i
                    if (i > maxD) maxD = i
                    break
                }
            }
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

    internal companion object {
        const val PRUNE = 0
        const val COST = 1
        const val PRUNE_LOWER = 2
        const val PRUNE_UPPER = 3
        private val BIG_LONG_MIN = bigIntOf(Long.MIN_VALUE)
        private val BIG_LONG_MAX = bigIntOf(Long.MAX_VALUE)
    }
}
