package com.eignex.klause.propagation.factor.table.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.inDomainAt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.mergeIntervals
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

// Reasons for Mdd deductions as cuts of the layered diagram over the domains at a past undo-log position. An edge
// on `[lo, hi]` from layer `i` is live while `[lo, hi]` overlaps `seq(i)`'s domain, and a cut edge cites the
// removals excluding its range. A symbol leaves `seq(i)` when each of its edges starts at a state the root cannot
// reach or ends at one that cannot reach acceptance; unreachability is explained by the state's edges on that side,
// each cut or leading to a state unreachable in turn, and each state is explained once per reason.
//
// A cost bound `cost >= L` holds because every live accepting path weighs at least `L`. A lighter path would use
// some cut edge, and every edge of such a path lies on an uncut path lighter than `L`, so citing each cut edge on
// such a path suffices. The upper bound is the mirror image.
@Suppress("LongParameterList")
internal class MddExplainer(
    private val seq: IntArray,
    private val numStatesPerLayer: IntArray,
    private val transitions: LongArray,
    private val recordStride: Int,
    private val initial: Int,
    private val accepting: IntArray,
    private val cost: Int,
    private val symbolHi: LongArray? = null,
    private val index: () -> MddTransitionIndex,
) {
    private val n = seq.size

    private fun recordHi(p: Int): Long = symbolHi?.get(p / recordStride) ?: transitions[p + 1]

    // A primitive SAM avoids boxing each edge. Native cannot inline this traversal inside Cut.
    private fun interface RecordVisitor {
        operator fun invoke(src: Int, lo: Long, hi: Long, dst: Int, weight: Long)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun prune(state: PropagationState, pos: Int, atTrail: Int, value: Long? = null): IntArray {
        val cut = Cut(state, atTrail, reachTo = pos, acceptFrom = pos + 1)
        val idx = index()
        if (value != null) {
            val symbols = idx.symbolSupports(transitions) { state.checkFiniteWork() }
            val explain = RecordVisitor { src, lo, hi, dst, _ ->
                if (cut.contains(pos, lo, hi)) {
                    check(!cut.fwd[pos][src] || !cut.bwd[pos + 1][dst]) {
                        "a removed mdd value must have no historical support"
                    }
                    cut.disconnected(pos, src, dst)
                }
            }
            if (symbols == null) {
                cut.forEachRecord(pos) { src, lo, hi, dst, weight ->
                    if (value in lo..hi) explain(src, lo, hi, dst, weight)
                }
            } else {
                symbols[pos].forEachRow(value, value, { row ->
                    val p = idx.fwdPtr[pos][row]
                    val dst = transitions[p + 2].toInt()
                    if (dst in 0 until numStatesPerLayer[pos + 1]) {
                        explain(transitions[p].toInt(), value, value, dst, 0L)
                    }
                }) { state.checkFiniteWork() }
            }
            return cut.finish()
        }
        if (symbolHi == null) {
            val supported = LongHashSet()
            cut.forEachRecord(pos) { src, lo, _, dst, _ ->
                if (cut.contains(pos, lo, lo) && cut.fwd[pos][src] && cut.bwd[pos + 1][dst]) supported.add(lo)
            }
            cut.forEachRecord(pos) { src, lo, _, dst, _ ->
                if (!cut.contains(pos, lo, lo) || lo in supported) return@forEachRecord
                cut.disconnected(pos, src, dst)
            }
            return cut.finish()
        }
        val rawLo = LongArrayList()
        val rawHi = LongArrayList()
        val domain = cut.domainOf(pos)
        cut.forEachRecord(pos) { src, lo, hi, dst, _ ->
            if (cut.contains(pos, lo, hi) && cut.fwd[pos][src] && cut.bwd[pos + 1][dst]) {
                rawLo.add(maxOf(lo, domain.min))
                rawHi.add(minOf(hi, domain.max))
            }
        }
        val survivors = mergeIntervals(rawLo, rawHi) { state.checkFiniteWork() }
        cut.forEachRecord(pos) { src, lo, hi, dst, _ ->
            if (!cut.contains(pos, lo, hi)) return@forEachRecord
            val clippedLo = maxOf(lo, domain.min)
            val clippedHi = minOf(hi, domain.max)
            if (survivors.covers(clippedLo, clippedHi)) return@forEachRecord
            cut.disconnected(pos, src, dst)
        }
        return cut.finish()
    }

    @Suppress("ReturnCount")
    fun pruneBound(state: PropagationState, pos: Int, lower: Boolean, bound: Long, atTrail: Int): IntArray {
        val cut = Cut(state, atTrail, reachTo = pos, acceptFrom = pos + 1)
        val root = state.rootDomains[seq[pos]]
        if (if (lower) bound <= root.min else bound >= root.max) return IntArray(0)
        val from = if (lower) root.min else bound + 1L
        val to = if (lower) bound - 1L else root.max
        cut.forEachRecord(pos) { src, lo, hi, dst, _ ->
            when {
                lo > to || hi < from -> Unit
                !cut.fwd[pos][src] || !cut.bwd[pos + 1][dst] -> cut.disconnected(pos, src, dst)
                lower -> cut.citeRange(pos, lo, minOf(hi, to))
                else -> cut.citeRange(pos, maxOf(lo, from), hi)
            }
        }
        return cut.finish()
    }

    fun conflict(state: PropagationState, atTrail: Int): IntArray {
        val cut = Cut(state, atTrail, reachTo = n, acceptFrom = n)
        if (accepting.any { it in 0 until numStatesPerLayer[n] && cut.fwd[n][it] }) {
            // Only the cost can then be at odds with the diagram.
            check(cost >= 0) { "an mdd without cost failed with an accepted word" }
            return costConflict(state, cut)
        }
        for (q in accepting) if (q in 0 until numStatesPerLayer[n]) cut.unreachable(n, q)
        return cut.finish()
    }

    fun costBound(state: PropagationState, lower: Boolean, atTrail: Int): IntArray {
        val cut = Cut(state, atTrail, reachTo = 0, acceptFrom = n)
        val bound = cut.livePathWeight(lower) ?: return cut.finish()
        cut.cutLighter(lower, bound)
        return cut.finish()
    }

    // The diagram still accepts a word, so the conflict is its weight against the cost domain: every live path
    // lies above the cost's upper bound, below its lower bound, or misses the fixed cost between the extrema.
    private fun costConflict(state: PropagationState, cut: Cut): IntArray {
        val d = state.domainAt(cost, cut.atTrail)
        val root = state.rootDomains[cost]
        val dMin = bigIntOf(d.min)
        val dMax = bigIntOf(d.max)
        val minLive = cut.livePathWeight(lower = true)
        val maxLive = cut.livePathWeight(lower = false)
        when {
            minLive == null || maxLive == null -> {
                for (q in accepting) if (q in 0 until numStatesPerLayer[n]) cut.unreachable(n, q)
            }
            minLive > dMax -> {
                if (d.max < root.max) cut.add(Lit.make(state.atomVarLe(cost, d.max), false))
                cut.cutLighter(lower = true, bound = dMax + BIG_ONE)
            }
            maxLive < dMin -> {
                if (d.min > root.min) cut.add(Lit.make(state.atomVarGe(cost, d.min), false))
                cut.cutLighter(lower = false, bound = dMin - BIG_ONE)
            }
            else -> {
                if (d.min > root.min) cut.add(Lit.make(state.atomVarGe(cost, d.min), false))
                if (d.max < root.max) cut.add(Lit.make(state.atomVarLe(cost, d.max), false))
                cut.cutReachingInterval(dMin, dMax)
            }
        }
        return cut.finish()
    }

    // Forward reachability holds up to layer `reachTo` and backward from layer `acceptFrom`. A prune walks the
    // prefix before its position and the suffix after it, a conflict the prefix alone, a cost bound neither.
    @Suppress("TooManyFunctions")
    private inner class Cut(
        private val state: PropagationState,
        val atTrail: Int,
        reachTo: Int,
        acceptFrom: Int,
    ) : ReasonLiterals() {
        private val idx = index()
        private val domains = Array(n) {
            state.checkFiniteWork()
            state.domainAt(seq[it], atTrail)
        }
        private val intervals = IntervalHistories(state, atTrail)
        private val excluded = MutableIntObjectMap<CutRanges>()
        val fwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        val bwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        private val explainedFwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        private val explainedBwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }

        init {
            if (initial in 0 until numStatesPerLayer[0]) fwd[0][initial] = true
            for (i in 0 until reachTo) markReachable(i)
            for (q in accepting) if (q in 0 until numStatesPerLayer[n]) bwd[n][q] = true
            for (i in n - 1 downTo acceptFrom) markAccepting(i)
        }

        // Both sweeps read an edge's past domain only while its far state is unmarked.
        private fun markReachable(layer: Int) {
            val head = idx.fwdHead[layer]
            val ptr = idx.fwdPtr[layer]
            val next = fwd[layer + 1]
            for (src in 0 until numStatesPerLayer[layer]) {
                state.checkFiniteWork()
                if (!fwd[layer][src]) continue
                for (k in head[src] until head[src + 1]) {
                    state.checkFiniteWork()
                    val p = ptr[k]
                    val dst = transitions[p + 2].toInt()
                    if (dst in next.indices && !next[dst] && contains(layer, transitions[p + 1], recordHi(p))) {
                        next[dst] = true
                    }
                }
            }
        }

        private fun markAccepting(layer: Int) {
            val head = idx.bwdHead[layer]
            val srcs = idx.bwdSrc[layer]
            val syms = idx.bwdSym[layer]
            val symsHi = idx.bwdSymHi?.get(layer)
            val previous = bwd[layer]
            for (dst in 0 until numStatesPerLayer[layer + 1]) {
                state.checkFiniteWork()
                if (!bwd[layer + 1][dst]) continue
                for (k in head[dst] until head[dst + 1]) {
                    state.checkFiniteWork()
                    val src = srcs[k]
                    val lo = syms[k]
                    if (src in previous.indices && !previous[src] && contains(layer, lo, symsHi?.get(k) ?: lo)) {
                        previous[src] = true
                    }
                }
            }
        }

        fun domainOf(pos: Int) = domains[pos]

        fun contains(pos: Int, lo: Long, hi: Long): Boolean {
            val v = seq[pos]
            val d = domains[pos]
            if (lo == hi) return state.inDomainAt(v, lo, atTrail, d)
            if (hi < d.min || lo > d.max) return false
            val a = maxOf(lo, d.min)
            val b = minOf(hi, d.max)
            if (d.overlapsRange(a, b)) return true
            return intervals[v].hasLaterHole(a, b)
        }

        fun forEachRecord(layer: Int, action: RecordVisitor) {
            val head = idx.fwdHead[layer]
            val ptr = idx.fwdPtr[layer]
            val numN = numStatesPerLayer[layer + 1]
            for (src in 0 until numStatesPerLayer[layer]) {
                state.checkFiniteWork()
                for (k in head[src] until head[src + 1]) {
                    state.checkFiniteWork()
                    val p = ptr[k]
                    val dst = transitions[p + 2].toInt()
                    val weight = if (cost >= 0) transitions[p + 3] else 0L
                    if (dst in 0 until numN) action(src, transitions[p + 1], recordHi(p), dst, weight)
                }
            }
        }

        fun disconnected(pos: Int, src: Int, dst: Int) =
            if (!fwd[pos][src]) unreachable(pos, src) else dead(pos + 1, dst)

        fun unreachable(layer: Int, q: Int) {
            val stack = IntArrayList()
            push(stack, explainedFwd, layer, q)
            while (stack.size > 0) {
                state.checkFiniteWork()
                val i = stack[stack.size - 2]
                val t = stack[stack.size - 1]
                stack.truncateTo(stack.size - 2)
                if (i == 0) continue // only the root begins reachable
                val head = idx.bwdHead[i - 1]
                val srcs = idx.bwdSrc[i - 1]
                val syms = idx.bwdSym[i - 1]
                val symsHi = idx.bwdSymHi?.get(i - 1)
                for (k in head[t] until head[t + 1]) {
                    state.checkFiniteWork()
                    val p = srcs[k]
                    if (p !in 0 until numStatesPerLayer[i - 1]) continue
                    if (!fwd[i - 1][p]) {
                        push(stack, explainedFwd, i - 1, p)
                    } else {
                        val lo = syms[k]
                        citeRange(i - 1, lo, symsHi?.get(k) ?: lo)
                    }
                }
            }
        }

        fun dead(layer: Int, q: Int) {
            val stack = IntArrayList()
            push(stack, explainedBwd, layer, q)
            while (stack.size > 0) {
                state.checkFiniteWork()
                val i = stack[stack.size - 2]
                val s = stack[stack.size - 1]
                stack.truncateTo(stack.size - 2)
                if (i == n) continue // a non-accepting final state accepts nothing
                val head = idx.fwdHead[i]
                val ptr = idx.fwdPtr[i]
                for (k in head[s] until head[s + 1]) {
                    state.checkFiniteWork()
                    val p = ptr[k]
                    val dst = transitions[p + 2].toInt()
                    if (dst !in 0 until numStatesPerLayer[i + 1]) continue
                    if (!bwd[i + 1][dst]) {
                        push(stack, explainedBwd, i + 1, dst)
                    } else {
                        citeRange(i, transitions[p + 1], recordHi(p))
                    }
                }
            }
        }

        fun livePathWeight(lower: Boolean): BigInt? {
            val best = extremeFromRoot(lower, live = true)
            var result: BigInt? = null
            for (q in accepting) {
                state.checkFiniteWork()
                if (q !in 0 until numStatesPerLayer[n]) continue
                val cand = best[n][q] ?: continue
                if (result == null || (if (lower) cand < result else cand > result)) result = cand
            }
            return result
        }

        // Cites each cut edge on an uncut path lighter than `bound` (`lower`), or heavier than it otherwise.
        fun cutLighter(lower: Boolean, bound: BigInt) {
            val from = extremeFromRoot(lower, live = false)
            val to = extremeToAccept(lower)
            for (i in 0 until n) {
                state.checkFiniteWork()
                forEachRecord(i) { src, lo, hi, dst, w ->
                    if (contains(i, lo, hi)) return@forEachRecord
                    val a = from[i][src] ?: return@forEachRecord
                    val b = to[i + 1][dst] ?: return@forEachRecord
                    val through = a + bigIntOf(w) + b
                    if (if (lower) through < bound else through > bound) citeRange(i, lo, hi)
                }
            }
        }

        // Cites each cut edge on an uncut accepting path whose weight interval overlaps [lo, hi].
        fun cutReachingInterval(lo: BigInt, hi: BigInt) {
            val minFrom = extremeFromRoot(lower = true, live = false)
            val maxFrom = extremeFromRoot(lower = false, live = false)
            val minTo = extremeToAccept(lower = true)
            val maxTo = extremeToAccept(lower = false)
            for (i in 0 until n) {
                state.checkFiniteWork()
                forEachRecord(i) { src, symLo, symHi, dst, w ->
                    if (contains(i, symLo, symHi)) return@forEachRecord
                    val aMin = minFrom[i][src] ?: return@forEachRecord
                    val bMin = minTo[i + 1][dst] ?: return@forEachRecord
                    val aMax = maxFrom[i][src] ?: return@forEachRecord
                    val bMax = maxTo[i + 1][dst] ?: return@forEachRecord
                    val bw = bigIntOf(w)
                    if (aMin + bw + bMin <= hi && aMax + bw + bMax >= lo) citeRange(i, symLo, symHi)
                }
            }
        }

        // Lightest (heaviest) weight from the root to each state, over live edges or the whole diagram.
        private fun extremeFromRoot(lower: Boolean, live: Boolean): Array<Array<BigInt?>> {
            val best = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
            if (initial in 0 until numStatesPerLayer[0]) best[0][initial] = BIG_ZERO
            for (i in 0 until n) {
                state.checkFiniteWork()
                forEachRecord(i) { src, lo, hi, dst, w ->
                    val base = best[i][src] ?: return@forEachRecord
                    if (live && !contains(i, lo, hi)) return@forEachRecord
                    val c = base + bigIntOf(w)
                    val prev = best[i + 1][dst]
                    if (prev == null || (if (lower) c < prev else c > prev)) best[i + 1][dst] = c
                }
            }
            return best
        }

        // Lightest (heaviest) weight from each state to acceptance over the whole diagram.
        private fun extremeToAccept(lower: Boolean): Array<Array<BigInt?>> {
            val best = Array(n + 1) { arrayOfNulls<BigInt>(numStatesPerLayer[it]) }
            for (q in accepting) if (q in 0 until numStatesPerLayer[n]) best[n][q] = BIG_ZERO
            for (i in n - 1 downTo 0) {
                state.checkFiniteWork()
                forEachRecord(i) { src, _, _, dst, w ->
                    val base = best[i + 1][dst] ?: return@forEachRecord
                    val c = base + bigIntOf(w)
                    val prev = best[i][src]
                    if (prev == null || (if (lower) c < prev else c > prev)) best[i][src] = c
                }
            }
            return best
        }

        private fun push(stack: IntArrayList, explained: Array<BooleanArray>, layer: Int, q: Int) {
            if (explained[layer][q]) return
            explained[layer][q] = true
            stack.add(layer)
            stack.add(q)
        }

        private fun cite(pos: Int, sym: Long) {
            add(state.exclusionLiteral(seq[pos], sym, atTrail, domains[pos]))
        }

        fun citeRange(pos: Int, lo: Long, hi: Long) {
            if (lo == hi) {
                cite(pos, lo)
                return
            }
            val v = seq[pos]
            val d = domains[pos]
            val root = state.rootDomains[v]
            if (lo < d.min && d.min > root.min && hi >= root.min) {
                add(Lit.make(state.atomVarGe(v, d.min), false))
            }
            if (hi > d.max && d.max < root.max && lo <= root.max) {
                add(Lit.make(state.atomVarLe(v, d.max), false))
            }
            val a = maxOf(lo, d.min)
            val b = minOf(hi, d.max)
            if (a <= b) {
                val ranges = excluded.getOrPut(v) { CutRanges() }
                ranges.lo.add(a)
                ranges.hi.add(b)
            }
        }

        // Many edges can cross the same cut. Visit each excluded value at most once per variable.
        fun finish(): IntArray {
            excluded.forEach { variable, ranges ->
                state.checkFiniteWork()
                val union = mergeIntervals(ranges.lo, ranges.hi) { state.checkFiniteWork() }
                val history = intervals[variable]
                for (i in 0 until union.lo.size) {
                    state.checkFiniteWork()
                    history.cite(union.lo[i], union.hi[i], ::add)
                }
            }
            return literals()
        }
    }

    private class CutRanges {
        val lo = LongArrayList()
        val hi = LongArrayList()
    }
}
