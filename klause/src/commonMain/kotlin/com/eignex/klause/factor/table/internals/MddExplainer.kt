package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.reasonOf
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet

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
        val cut = Cut(state, atTrail)
        val idx = index()
        if (value != null) {
            val symbols = idx.symbolSupports(transitions) { state.checkFiniteWork() }
            val explain = RecordVisitor { src, lo, hi, dst, _ ->
                if (cut.contains(pos, lo, hi)) {
                    check(!cut.fwd[pos][src] || !cut.bwd[pos + 1][dst]) {
                        "a removed mdd value must have no historical support"
                    }
                    if (!cut.fwd[pos][src]) cut.unreachable(pos, src) else cut.dead(pos + 1, dst)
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
            return cut.literals()
        }
        if (symbolHi == null) {
            val supported = LongHashSet()
            cut.forEachRecord(pos) { src, lo, _, dst, _ ->
                if (cut.contains(pos, lo, lo) && cut.fwd[pos][src] && cut.bwd[pos + 1][dst]) supported.add(lo)
            }
            cut.forEachRecord(pos) { src, lo, _, dst, _ ->
                if (!cut.contains(pos, lo, lo) || lo in supported) return@forEachRecord
                if (!cut.fwd[pos][src]) cut.unreachable(pos, src) else cut.dead(pos + 1, dst)
            }
            return cut.literals()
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
        val (mergedLo, mergedHi) = mergeIntervals(rawLo, rawHi)
        cut.forEachRecord(pos) { src, lo, hi, dst, _ ->
            if (!cut.contains(pos, lo, hi)) return@forEachRecord
            val clippedLo = maxOf(lo, domain.min)
            val clippedHi = minOf(hi, domain.max)
            if (intervalCovered(mergedLo, mergedHi, clippedLo, clippedHi)) return@forEachRecord
            if (!cut.fwd[pos][src]) cut.unreachable(pos, src) else cut.dead(pos + 1, dst)
        }
        return cut.literals()
    }

    @Suppress("ReturnCount")
    fun pruneBound(state: PropagationState, pos: Int, lower: Boolean, bound: Long, atTrail: Int): IntArray {
        val cut = Cut(state, atTrail)
        val root = state.rootDomains[seq[pos]]
        if (lower) {
            if (bound <= root.min) return IntArray(0)
            cut.forEachRecord(pos) { src, lo, hi, dst, _ ->
                if (lo >= bound || hi < root.min) return@forEachRecord
                when {
                    !cut.fwd[pos][src] -> cut.unreachable(pos, src)
                    !cut.bwd[pos + 1][dst] -> cut.dead(pos + 1, dst)
                    else -> cut.citeRange(pos, lo, minOf(hi, bound - 1L))
                }
            }
        } else {
            if (bound >= root.max) return IntArray(0)
            cut.forEachRecord(pos) { src, lo, hi, dst, _ ->
                if (hi <= bound || lo > root.max) return@forEachRecord
                when {
                    !cut.fwd[pos][src] -> cut.unreachable(pos, src)
                    !cut.bwd[pos + 1][dst] -> cut.dead(pos + 1, dst)
                    else -> cut.citeRange(pos, maxOf(lo, bound + 1L), hi)
                }
            }
        }
        return cut.literals()
    }

    fun conflict(state: PropagationState, atTrail: Int): IntArray {
        val cut = Cut(state, atTrail)
        if (accepting.any { it in 0 until numStatesPerLayer[n] && cut.fwd[n][it] }) {
            // Only the cost can then be at odds with the diagram.
            check(cost >= 0) { "an mdd without cost failed with an accepted word" }
            return costConflict(state, cut)
        }
        for (q in accepting) if (q in 0 until numStatesPerLayer[n]) cut.unreachable(n, q)
        return cut.literals()
    }

    fun costBound(state: PropagationState, lower: Boolean, atTrail: Int): IntArray {
        val cut = Cut(state, atTrail)
        cut.cutLighter(lower, cut.livePathWeight(lower))
        return cut.literals()
    }

    // The diagram still accepts a word, so the conflict is its weight against the cost's bounds: every live path
    // weighs more than the cost's upper bound allows, or less than its lower bound.
    private fun costConflict(state: PropagationState, cut: Cut): IntArray {
        val d = state.domainAt(cost, cut.atTrail)
        val root = state.rootDomains[cost]
        if (cut.livePathWeight(lower = true) > d.max) {
            if (d.max < root.max) cut.add(Lit.make(state.atomVarLe(cost, d.max), false))
            cut.cutLighter(lower = true, bound = d.max + 1)
        } else {
            if (d.min > root.min) cut.add(Lit.make(state.atomVarGe(cost, d.min), false))
            cut.cutLighter(lower = false, bound = d.min - 1)
        }
        return cut.literals()
    }

    private fun mergeIntervals(rawLo: LongArrayList, rawHi: LongArrayList): Pair<LongArrayList, LongArrayList> {
        val count = rawLo.size
        if (count == 0) return LongArrayList(0) to LongArrayList(0)
        val order = argsortBy(count) { a, b ->
            val cmp = rawLo[a].compareTo(rawLo[b])
            if (cmp != 0) cmp else rawHi[a].compareTo(rawHi[b])
        }
        val mergedLo = LongArrayList(count)
        val mergedHi = LongArrayList(count)
        var curLo = rawLo[order[0]]
        var curHi = rawHi[order[0]]
        for (k in 1 until count) {
            val nextLo = rawLo[order[k]]
            val nextHi = rawHi[order[k]]
            if (curHi == Long.MAX_VALUE || nextLo <= curHi + 1L) {
                if (nextHi > curHi) curHi = nextHi
            } else {
                mergedLo.add(curLo)
                mergedHi.add(curHi)
                curLo = nextLo
                curHi = nextHi
            }
        }
        mergedLo.add(curLo)
        mergedHi.add(curHi)
        return mergedLo to mergedHi
    }

    private fun intervalCovered(mergedLo: LongArrayList, mergedHi: LongArrayList, lo: Long, hi: Long): Boolean {
        var left = 0
        var right = mergedLo.size - 1
        while (left <= right) {
            val mid = (left + right) ushr 1
            when {
                lo < mergedLo[mid] -> right = mid - 1
                lo > mergedHi[mid] -> left = mid + 1
                else -> return hi <= mergedHi[mid]
            }
        }
        return false
    }

    @Suppress("TooManyFunctions")
    private inner class Cut(private val state: PropagationState, val atTrail: Int) {
        private val idx = index()
        private val domains = Array(n) { state.domainAt(seq[it], atTrail) }
        val fwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        val bwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        private val explainedFwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        private val explainedBwd = Array(n + 1) { BooleanArray(numStatesPerLayer[it]) }
        private val seen = IntHashSet()
        private val out = IntArrayList()

        init {
            if (initial in 0 until numStatesPerLayer[0]) fwd[0][initial] = true
            for (i in 0 until n) {
                state.checkFiniteWork()
                forEachRecord(i) { src, lo, hi, dst, _ ->
                    if (fwd[i][src] && contains(i, lo, hi)) fwd[i + 1][dst] = true
                }
            }
            for (q in accepting) if (q in 0 until numStatesPerLayer[n]) bwd[n][q] = true
            for (i in n - 1 downTo 0) {
                state.checkFiniteWork()
                forEachRecord(i) { src, lo, hi, dst, _ ->
                    if (bwd[i + 1][dst] && contains(i, lo, hi)) bwd[i][src] = true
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
            return state.boundHistory.hasHoleCarvedAfter(v, a, b, atTrail)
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

        fun livePathWeight(lower: Boolean): Long {
            val best = extremeFromRoot(lower, live = true)
            var w = if (lower) INF else -INF
            for (q in accepting) {
                state.checkFiniteWork()
                if (q !in 0 until numStatesPerLayer[n]) continue
                w = if (lower) minOf(w, best[n][q]) else maxOf(w, best[n][q])
            }
            return w
        }

        // Cites each cut edge on an uncut path lighter than `bound` (`lower`), or heavier than it otherwise.
        fun cutLighter(lower: Boolean, bound: Long) {
            val from = extremeFromRoot(lower, live = false)
            val to = extremeToAccept(lower)
            val none = if (lower) INF else -INF
            for (i in 0 until n) {
                state.checkFiniteWork()
                forEachRecord(i) { src, lo, hi, dst, w ->
                    if (contains(i, lo, hi)) return@forEachRecord
                    val a = from[i][src]
                    val b = to[i + 1][dst]
                    if (a == none || b == none) return@forEachRecord
                    val through = a + w + b
                    if (if (lower) through < bound else through > bound) citeRange(i, lo, hi)
                }
            }
        }

        // Lightest (heaviest) weight from the root to each state, over live edges or the whole diagram.
        private fun extremeFromRoot(lower: Boolean, live: Boolean): Array<LongArray> {
            val none = if (lower) INF else -INF
            val best = Array(n + 1) { LongArray(numStatesPerLayer[it]) { none } }
            if (initial in 0 until numStatesPerLayer[0]) best[0][initial] = 0L
            for (i in 0 until n) {
                state.checkFiniteWork()
                forEachRecord(i) { src, lo, hi, dst, w ->
                    if (best[i][src] == none || (live && !contains(i, lo, hi))) return@forEachRecord
                    val c = best[i][src] + w
                    if (if (lower) c < best[i + 1][dst] else c > best[i + 1][dst]) best[i + 1][dst] = c
                }
            }
            return best
        }

        // Lightest (heaviest) weight from each state to acceptance over the whole diagram.
        private fun extremeToAccept(lower: Boolean): Array<LongArray> {
            val none = if (lower) INF else -INF
            val best = Array(n + 1) { LongArray(numStatesPerLayer[it]) { none } }
            for (q in accepting) if (q in 0 until numStatesPerLayer[n]) best[n][q] = 0L
            for (i in n - 1 downTo 0) {
                state.checkFiniteWork()
                forEachRecord(i) { src, _, _, dst, w ->
                    if (best[i + 1][dst] == none) return@forEachRecord
                    val c = best[i + 1][dst] + w
                    if (if (lower) c < best[i][src] else c > best[i][src]) best[i][src] = c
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
            val lit = state.exclusionLiteral(seq[pos], sym, atTrail, domains[pos])
            if (lit != Lit.NONE) add(lit)
        }

        @Suppress("NestedBlockDepth")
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
                state.boundHistory.forEachHoleCarvedAtMost(v, a, b, atTrail) { value ->
                    state.checkFiniteWork()
                    cite(pos, value)
                }
                var history = state.boundHistory.latestSurvivorRestriction(v)
                while (history != null) {
                    state.checkFiniteWork()
                    val entry = history
                    if (entry.position <= atTrail && entry.level > 0 && entry.before.overlapsRange(a, b)) {
                        val reason = entry.reason
                        if (reason != null) {
                            state.reasonOf(reason)?.forEach(::add)
                        } else {
                            // An unexplained restriction is a decision (e.g. assumption seeding); cite the values
                            // it excluded inside [a, b] so conflict analysis keeps the decision premises.
                            val beforeMembers = entry.before.spanOrNull(entry.after.holeCount)
                            if (beforeMembers != null) {
                                beforeMembers.forEach { value ->
                                    state.checkFiniteWork()
                                    if (value in a..b && value !in entry.after) cite(pos, value)
                                }
                            } else {
                                entry.after.forEachHoleInRange(a, b) { value ->
                                    state.checkFiniteWork()
                                    if (value in entry.before) cite(pos, value)
                                }
                            }
                        }
                    }
                    history = entry.previous
                }
            }
        }

        fun add(lit: Int) {
            if (seen.add(lit)) out.add(lit)
        }

        fun literals(): IntArray = out.toIntArray()
    }

    private companion object {
        const val INF = Long.MAX_VALUE / 4
    }
}
