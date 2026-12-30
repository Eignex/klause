package com.eignex.klause.factor.global

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevIntArray
import com.eignex.klause.propagation.absenceLiteral
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.deductionReason
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.inDomainAt
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

// Canonical view of a value precedence chain shared by propagation and local search.
// Keeping only the first occurrence of each variable in `xs` preserves exact semantics because a later
// occurrence of the same variable never alters any value's first occurrence; distinct variables then
// satisfy the independent-domain premise of Law & Lee's prefix DP. Any duplicate value in `values`
// introduces a cycle `v_a -> ... -> v_b = v_a`, making every value from the earliest repeated index
// onward statically impossible.
internal class ValuePrecedeChainSpec(rawValues: LongArray, rawXs: IntArray, val covered: Boolean) {
    val uniqueXs: IntArray
    val activeValues: LongArray
    val forbiddenList: LongArray
    val forbiddenSet: LongHashSet
    val valueToRank: MutableLongIntMap
    val unsatisfiable: Boolean

    init {
        val seenVars = IntHashSet(rawXs.size)
        var hasDupVar = false
        for (v in rawXs) {
            if (!seenVars.add(v)) {
                hasDupVar = true
                break
            }
        }
        uniqueXs = if (!hasDupVar) {
            rawXs
        } else {
            seenVars.clear()
            val out = IntArrayList(rawXs.size)
            for (v in rawXs) {
                if (seenVars.add(v)) out.add(v)
            }
            out.toIntArray()
        }

        val firstIndex = MutableLongIntMap(rawValues.size)
        var cycleStart = rawValues.size
        for (r in rawValues.indices) {
            val value = rawValues[r]
            val prev = firstIndex.getOrDefault(value, -1)
            if (prev >= 0) {
                if (prev < cycleStart) cycleStart = prev
            } else {
                firstIndex.put(value, r)
            }
        }

        activeValues = if (cycleStart == rawValues.size) rawValues else rawValues.copyOf(cycleStart)
        if (cycleStart < rawValues.size) {
            val fSet = LongHashSet(rawValues.size - cycleStart)
            val fList = LongArrayList(rawValues.size - cycleStart)
            for (r in cycleStart until rawValues.size) {
                val value = rawValues[r]
                if (fSet.add(value)) fList.add(value)
            }
            forbiddenSet = fSet
            forbiddenList = fList.toLongArray()
        } else {
            forbiddenSet = LongHashSet()
            forbiddenList = emptyLongArray()
        }

        val ranks = MutableLongIntMap(activeValues.size)
        for (r in activeValues.indices) ranks.put(activeValues[r], r)
        valueToRank = ranks
        unsatisfiable = covered && (cycleStart < rawValues.size || uniqueXs.size < activeValues.size)
    }
}

private const val REASON_FORWARD = 0
private const val REASON_FORWARD_UB_END = 1
private const val REASON_FORWARD_LB_LO = 2
private const val REASON_FORWARD_LB_END = 3
private const val REASON_FORWARD_UB_LO = 4
private const val REASON_PIN = 5

internal class ValuePrecedeChainPropagator(
    values: LongArray,
    xs: IntArray,
    covered: Boolean = false,
) : InterruptiblePropagator {

    private val spec = ValuePrecedeChainSpec(values, xs, covered)
    private val uniqueXs = spec.uniqueXs
    private val activeValues = spec.activeValues
    private val forbiddenList = spec.forbiddenList
    private val valueToRank = spec.valueToRank
    private val covered = spec.covered
    private val n = uniqueXs.size
    private val m = activeValues.size

    private val suffixMin = LongArray(m)
    private val suffixMax = LongArray(m)
    private val contiguousAscending: Boolean
    private val contiguousDescending: Boolean

    init {
        if (m > 0) {
            var lo = activeValues[m - 1]
            var hi = lo
            suffixMin[m - 1] = lo
            suffixMax[m - 1] = hi
            for (r in m - 2 downTo 0) {
                val v = activeValues[r]
                if (v < lo) lo = v
                if (v > hi) hi = v
                suffixMin[r] = lo
                suffixMax[r] = hi
            }
        }
        var asc = m >= 2
        var desc = m >= 2
        for (r in 1 until m) {
            val prev = activeValues[r - 1]
            val cur = activeValues[r]
            if (asc && (prev == Long.MAX_VALUE || cur != prev + 1L)) asc = false
            if (desc && (prev == Long.MIN_VALUE || cur != prev - 1L)) desc = false
            if (!asc && !desc) break
        }
        contiguousAscending = asc
        contiguousDescending = desc
    }

    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(uniqueXs)

    override val consumesIntEventDelta: Boolean = true

    override fun interrupted(state: PropagationState, factorId: Int) {
        (state.refPayload[factorId] as? VpcState)?.needsFullPass = true
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.failureReason ?: collectHoleAndBoundAntecedents(state, uniqueXs)

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray = when (payload[0]) {
        REASON_FORWARD -> buildForwardReason(state, payload[1], atTrail)
        REASON_FORWARD_UB_END -> buildForwardBoundReason(
            state, payload[1], upper = true, need = activeValues[m - 1], atTrail = atTrail, atLevel = atLevel,
        )
        REASON_FORWARD_LB_LO -> buildForwardBoundReason(
            state, payload[1], upper = false, need = activeValues[payload[2]], atTrail = atTrail, atLevel = atLevel,
        )
        REASON_FORWARD_LB_END -> buildForwardBoundReason(
            state, payload[1], upper = false, need = activeValues[m - 1], atTrail = atTrail, atLevel = atLevel,
        )
        REASON_FORWARD_UB_LO -> buildForwardBoundReason(
            state, payload[1], upper = true, need = activeValues[payload[2]], atTrail = atTrail, atLevel = atLevel,
        )
        REASON_PIN -> buildPinReason(state, payload[1], payload[2], payload[3], atTrail)
        else -> error("unknown ValuePrecedeChain reason kind ${payload[0]}")
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (spec.unsatisfiable) {
            state.failureReason = emptyIntArray()
            return false
        }
        val st = (state.refPayload[factorId] as? VpcState) ?: run {
            val fresh = VpcState(state, n, m)
            state.refPayload[factorId] = fresh
            fresh
        }
        val dirty = state.drainIntEventDirtyVars(factorId)
        if (!st.needsFullPass && dirty.isEmpty()) return true
        st.needsFullPass = true

        if (!pruneForbidden(state, st)) return false
        if (m == 0 || (m == 1 && !covered)) {
            st.needsFullPass = false
            return true
        }

        computeForward(state, st)
        if (!computeBackward(state, st)) return false
        if (!applyPruning(state, st)) return false

        st.needsFullPass = false
        return true
    }

    private fun pruneForbidden(state: PropagationState, st: VpcState): Boolean {
        if (forbiddenList.isEmpty() || st.forbiddenPruned.value != 0) return true
        for (i in 0 until n) {
            val v = uniqueXs[i]
            for (f in forbiddenList) {
                state.checkFiniteWork()
                if (f in state.intDomains[v]) {
                    val ant = if (state.currentLevel == 0) null else emptyIntArray()
                    if (!state.excludeIntValue(v, f, ant)) {
                        state.failureReason = if (state.rootDomains[v].isFixed) {
                            emptyIntArray()
                        } else {
                            intArrayOf(Lit.make(state.atomVarEq(v, f), false))
                        }
                        return false
                    }
                }
            }
        }
        st.forbiddenPruned.set(1)
        return true
    }

    // `maxA[i]` is the maximum chain prefix length achievable using `uniqueXs[0 until i]`.
    private fun computeForward(state: PropagationState, st: VpcState) {
        val maxA = st.maxA
        maxA[0] = 0
        var a = 0
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (a < m && activeValues[a] in state.intDomains[uniqueXs[i]]) a++
            maxA[i + 1] = a
        }
    }

    // `minB[i]` is the minimum chain prefix length required before position `i` so the suffix
    // `uniqueXs[i until n]` can satisfy all forced chain occurrences and reach `m` when covered.
    // `anchor[i]` is the earliest index >= `i` where `minB` jumped (or `n` when anchored by `covered`).
    private fun computeBackward(state: PropagationState, st: VpcState): Boolean {
        val maxA = st.maxA
        val minB = st.minB
        val anchor = st.anchor
        val anchorRank = st.anchorRank
        var b = if (covered) m else 0
        minB[n] = b
        anchor[n] = n
        anchorRank[n] = b
        if (b > maxA[n]) {
            state.failureReason = buildConflictReason(state, pos = n, anc = n, ancRank = b)
            return false
        }
        for (i in n - 1 downTo 0) {
            state.checkFiniteWork()
            val d = state.intDomains[uniqueXs[i]]
            if (b > 0 && activeValues[b - 1] in d) {
                b--
                minB[i] = b
                anchor[i] = anchor[i + 1]
                anchorRank[i] = anchorRank[i + 1]
            } else {
                val raised = minRankExceeding(state, st, i, d, b)
                if (raised > b) {
                    b = raised
                    minB[i] = b
                    anchor[i] = i
                    anchorRank[i] = b
                } else {
                    minB[i] = b
                    anchor[i] = anchor[i + 1]
                    anchorRank[i] = anchorRank[i + 1]
                }
            }
            if (b > maxA[i]) {
                state.failureReason = buildConflictReason(state, pos = i, anc = anchor[i], ancRank = anchorRank[i])
                return false
            }
        }
        return true
    }

    // Returns `max(b, r_min(d))` where `r_min(d)` is -1 if `d` holds any non-chain value, else the
    // minimum chain rank in `d`. Uses pigeonhole, boundary, and cached-witness checks to stay O(1)
    // whenever `d` is not contained in `{activeValues[b + 1], ..., activeValues[m - 1]}`.
    @Suppress("ReturnCount")
    private fun minRankExceeding(state: PropagationState, st: VpcState, i: Int, d: IntDomain, b: Int): Int {
        if (b >= m - 1) return b
        if (d.min == d.max) {
            val rank = valueToRank.getOrDefault(d.min, -1)
            return if (rank > b) rank else b
        }
        if (d.valueCount > (m - 1 - b).toLong()) return b
        if (activeValues[b] in d) return b
        if (st.hasWitness[i]) {
            val w = st.witness[i]
            if (w in d && valueToRank.getOrDefault(w, -1) <= b) return b
        }
        val rMin = valueToRank.getOrDefault(d.min, -1)
        if (rMin <= b) {
            st.witness[i] = d.min
            st.hasWitness[i] = true
            return b
        }
        val rMax = valueToRank.getOrDefault(d.max, -1)
        if (rMax <= b) {
            st.witness[i] = d.max
            st.hasWitness[i] = true
            return b
        }
        val span = requireNotNull(d.spanOrNull())
        var best = minOf(rMin, rMax)
        span.forEachValue { w ->
            state.checkFiniteWork()
            val r = valueToRank.getOrDefault(w, -1)
            if (r <= b) {
                st.witness[i] = w
                st.hasWitness[i] = true
                return b
            }
            if (r < best) best = r
        }
        return best
    }

    // Forward order preserves both explanation invariants across multiple deductions in one pass:
    // earlier deductions never remove `activeValues[maxA[k]]`, and later positions remain untouched
    // when backward reasons reference `i + 1 .. anchor[i + 1]`.
    private fun applyPruning(state: PropagationState, st: VpcState): Boolean {
        val maxA = st.maxA
        val minB = st.minB
        val anchor = st.anchor
        val anchorRank = st.anchorRank
        for (i in 0 until n) {
            state.checkFiniteWork()
            val v = uniqueXs[i]
            val u = maxA[i]
            if (u < minB[i + 1]) {
                val target = activeValues[u]
                val d = state.intDomains[v]
                if (d.min != target || d.max != target) {
                    val anc = anchor[i + 1]
                    val ancRank = anchorRank[i + 1]
                    val ant = state.deductionReason(
                        payload = { intArrayOf(REASON_PIN, i, anc, ancRank) },
                        eager = { buildPinReason(state, i, anc, ancRank, state.undo.size) },
                    )
                    if (!state.tightenIntMin(v, target, ant) || !state.tightenIntMax(v, target, ant)) {
                        val base = buildPinReason(state, i, anc, ancRank, state.undo.size)
                        val own = collectHoleAndBoundAntecedents(state, intArrayOf(v)) ?: emptyIntArray()
                        state.failureReason = base + own
                        return false
                    }
                }
                val nextPruned = u + 1
                if (nextPruned < st.prunedFrom[i]) st.prunedFrom[i] = nextPruned
            } else {
                val lo = u + 1
                val hi = st.prunedFrom[i]
                if (lo < hi) {
                    if (!pruneTail(state, i, v, lo, hi)) return false
                    st.prunedFrom[i] = lo
                }
            }
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun pruneTail(state: PropagationState, i: Int, v: Int, lo: Int, hi: Int): Boolean {
        val d = state.intDomains[v]
        if (d.max < suffixMin[lo] || d.min > suffixMax[lo]) return true
        if (contiguousAscending) {
            val handled = pruneContiguousAscending(state, i, v, d, lo)
            if (handled != 0) return handled > 0
        } else if (contiguousDescending) {
            val handled = pruneContiguousDescending(state, i, v, d, lo)
            if (handled != 0) return handled > 0
        }
        for (r in lo until hi) {
            state.checkFiniteWork()
            val target = activeValues[r]
            if (target in state.intDomains[v]) {
                val ant = state.deductionReason(
                    payload = { intArrayOf(REASON_FORWARD, i) },
                    eager = { buildForwardReason(state, i, state.undo.size) },
                )
                if (!state.excludeIntValue(v, target, ant)) {
                    val base = buildForwardReason(state, i, state.undo.size)
                    val own = collectHoleAndBoundAntecedents(state, intArrayOf(v)) ?: emptyIntArray()
                    state.failureReason = base + own
                    return false
                }
            }
        }
        return true
    }

    // Returns 1 when pruned successfully via a single bound tightening, -1 on conflict, 0 to fall back.
    @Suppress("ReturnCount")
    private fun pruneContiguousAscending(
        state: PropagationState,
        i: Int,
        v: Int,
        d: IntDomain,
        lo: Int,
    ): Int {
        val lowVal = activeValues[lo]
        val highVal = activeValues[m - 1]
        if (d.max <= highVal) {
            if (d.max < lowVal) return 1
            val ok = tightenForwardBound(
                state, i, v, upper = true, bound = lowVal - 1L, need = highVal,
                reasonKind = REASON_FORWARD_UB_END, extra = -1,
            )
            return if (ok) 1 else -1
        }
        if (d.min >= lowVal) {
            if (d.min > highVal) return 1
            val ok = tightenForwardBound(
                state, i, v, upper = false, bound = highVal + 1L, need = lowVal,
                reasonKind = REASON_FORWARD_LB_LO, extra = lo,
            )
            return if (ok) 1 else -1
        }
        return 0
    }

    @Suppress("ReturnCount")
    private fun pruneContiguousDescending(
        state: PropagationState,
        i: Int,
        v: Int,
        d: IntDomain,
        lo: Int,
    ): Int {
        val lowVal = activeValues[m - 1]
        val highVal = activeValues[lo]
        if (d.min >= lowVal) {
            if (d.min > highVal) return 1
            val ok = tightenForwardBound(
                state, i, v, upper = false, bound = highVal + 1L, need = lowVal,
                reasonKind = REASON_FORWARD_LB_END, extra = -1,
            )
            return if (ok) 1 else -1
        }
        if (d.max <= highVal) {
            if (d.max < lowVal) return 1
            val ok = tightenForwardBound(
                state, i, v, upper = true, bound = lowVal - 1L, need = highVal,
                reasonKind = REASON_FORWARD_UB_LO, extra = lo,
            )
            return if (ok) 1 else -1
        }
        return 0
    }

    @Suppress("LongParameterList")
    private fun tightenForwardBound(
        state: PropagationState,
        i: Int,
        v: Int,
        upper: Boolean,
        bound: Long,
        need: Long,
        reasonKind: Int,
        extra: Int,
    ): Boolean {
        val ant = state.deductionReason(
            payload = { if (extra < 0) intArrayOf(reasonKind, i) else intArrayOf(reasonKind, i, extra) },
            eager = { buildForwardBoundReason(state, i, upper, need, state.undo.size, state.currentLevel) },
        )
        val ok = if (upper) state.tightenIntMax(v, bound, ant) else state.tightenIntMin(v, bound, ant)
        if (!ok) {
            val base = buildForwardBoundReason(state, i, upper, need, state.undo.size, state.currentLevel)
            val own = collectHoleAndBoundAntecedents(state, intArrayOf(v)) ?: emptyIntArray()
            state.failureReason = base + own
            return false
        }
        return true
    }

    // Replays the forward pass up to `pos` at `atTrail`: citing only the positions that failed to
    // advance proves `state(pos) <= maxA[pos]`.
    private fun addForwardReason(state: PropagationState, pos: Int, atTrail: Int, out: IntArrayList) {
        var a = 0
        for (k in 0 until pos) {
            state.checkFiniteWork()
            if (a == m) break
            val vk = uniqueXs[k]
            val target = activeValues[a]
            if (state.inDomainAt(vk, target, atTrail)) {
                a++
            } else {
                val lit = state.absenceLiteral(vk, target, atTrail)
                if (lit != Lit.NONE) out.add(lit)
            }
        }
    }

    // Explains why `state(pos) >= minB[pos]` from the anchor `anc` (either `n` for `covered`, or the
    // earliest position `anc >= pos` whose domain is contained in `{activeValues[ancRank], ...}`).
    private fun addBackwardReason(
        state: PropagationState,
        pos: Int,
        anc: Int,
        ancRank: Int,
        atTrail: Int,
        out: IntArrayList,
    ) {
        if (anc < n) {
            addAnchorReason(state, uniqueXs[anc], ancRank, atTrail, out)
        }
        var b = ancRank
        for (k in anc - 1 downTo pos) {
            state.checkFiniteWork()
            if (b <= 0) break
            val vk = uniqueXs[k]
            val target = activeValues[b - 1]
            if (state.inDomainAt(vk, target, atTrail)) {
                b--
            } else {
                val lit = state.absenceLiteral(vk, target, atTrail)
                if (lit != Lit.NONE) out.add(lit)
            }
        }
    }

    // Proves `D_atTrail(v) subseteq {activeValues[ancRank], ..., activeValues[m - 1]}`.
    private fun addAnchorReason(
        state: PropagationState,
        v: Int,
        ancRank: Int,
        atTrail: Int,
        out: IntArrayList,
    ) {
        val d = if (state.undoLogging) state.domainAt(v, atTrail) else state.intDomains[v]
        val root = state.rootDomains[v]
        if (d.min == d.max) {
            if (root.min != root.max) out.add(Lit.make(state.atomVarEq(v, d.min), false))
            return
        }
        if (d.min > root.min) out.add(Lit.make(state.atomVarGe(v, d.min), false))
        if (d.max < root.max) out.add(Lit.make(state.atomVarLe(v, d.max), false))
        if (d.holeCount == 0L) return
        val lo = d.min + 1L
        val hi = d.max - 1L
        if (lo > hi) return
        if (root.spanOrNull(d.holeCount) == null) {
            d.forEachHoleInRange(lo, hi) { h ->
                state.checkFiniteWork()
                if (h in root && valueToRank.getOrDefault(h, -1) < ancRank && !state.inDomainAt(v, h, atTrail, d)) {
                    val lit = state.absenceLiteral(v, h, atTrail, d)
                    if (lit != Lit.NONE) out.add(lit)
                }
            }
        } else {
            var h = root.ceilingOrNull(lo)
            while (h != null && h <= hi) {
                state.checkFiniteWork()
                if (valueToRank.getOrDefault(h, -1) < ancRank && !state.inDomainAt(v, h, atTrail, d)) {
                    val lit = state.absenceLiteral(v, h, atTrail, d)
                    if (lit != Lit.NONE) out.add(lit)
                }
                h = if (h == hi) null else root.higher(h)
            }
        }
    }

    private fun buildForwardReason(state: PropagationState, pos: Int, atTrail: Int): IntArray {
        val out = IntArrayList()
        addForwardReason(state, pos, atTrail, out)
        return out.toIntArray()
    }

    @Suppress("LongParameterList")
    private fun buildForwardBoundReason(
        state: PropagationState,
        pos: Int,
        upper: Boolean,
        need: Long,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        val out = IntArrayList()
        addForwardReason(state, pos, atTrail, out)
        val boundLit = state.boundLiteral(
            uniqueXs[pos],
            lower = !upper,
            need = need,
            atTrail = atTrail,
            atLevel = atLevel,
        )
        if (boundLit != Lit.NONE) out.add(boundLit)
        return out.toIntArray()
    }

    private fun buildPinReason(
        state: PropagationState,
        pos: Int,
        anc: Int,
        ancRank: Int,
        atTrail: Int,
    ): IntArray {
        val out = IntArrayList()
        addForwardReason(state, pos, atTrail, out)
        addBackwardReason(state, pos + 1, anc, ancRank, atTrail, out)
        return out.toIntArray()
    }

    private fun buildConflictReason(state: PropagationState, pos: Int, anc: Int, ancRank: Int): IntArray {
        val atTrail = state.undo.size
        val out = IntArrayList()
        addForwardReason(state, pos, atTrail, out)
        addBackwardReason(state, pos, anc, ancRank, atTrail, out)
        return out.toIntArray()
    }
}

internal class VpcState(state: PropagationState, n: Int, m: Int) {
    var needsFullPass: Boolean = true
    val forbiddenPruned = RevInt(state, 0)
    val prunedFrom = RevIntArray(state, n, m)
    val maxA = IntArray(n + 1)
    val minB = IntArray(n + 1)
    val anchor = IntArray(n + 1)
    val anchorRank = IntArray(n + 1)
    val witness = LongArray(n)
    val hasWitness = BooleanArray(n)
}
