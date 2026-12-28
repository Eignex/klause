package com.eignex.klause.factor.table

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.table.internals.ElementCache
import com.eignex.klause.factor.table.internals.ElementConstState
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.absenceLiteral
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.util.partitionPoint
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList

internal class ElementPropagator(
    val intVars: IntArray,
    val idx: Int,
    val result: Int,
    val arr: LongArray,
    val arrIsVars: Boolean,
    val indexOffset: Int,
) : Propagator {

    override val initialIntEventWatches: IntArray? = if (!arrIsVars) null else IntEvent.allEventWatches(intVars)

    override val consumesIntEventDelta: Boolean = arrIsVars

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        if (arrIsVars) {
            explained(state, payload, atTrail, atLevel).literals()
        } else {
            (state.refPayload[factorId] as ElementConstState).explain(state, payload, atTrail)
        }

    private fun explained(state: PropagationState, payload: IntArray, atTrail: Int, atLevel: Int): ReasonLiterals =
        ReasonLiterals().apply {
            when (val tag = payload[0]) {
                REASON_DISJOINT -> disjointAt(state, payload[1], atTrail, atLevel)

                REASON_RESULT_MIN, REASON_RESULT_MAX -> {
                    val liveCells = collectIndexExclusionsAndLiveCells(state, atTrail)
                    val bound = unpackLong(payload, 0)
                    for (i in 0 until liveCells.size) {
                        add(state.boundLiteral(liveCells[i], tag == REASON_RESULT_MIN, bound, atTrail, atLevel))
                    }
                }

                REASON_RESULT_HOLES -> resultUnsupported(state, payload, atTrail)

                REASON_SEL_MIN, REASON_SEL_MAX -> {
                    selectedIndex(state, payload)
                    add(state.boundLiteral(result, tag == REASON_SEL_MIN, unpackLong(payload, 1), atTrail, atLevel))
                }

                REASON_SEL_HOLES -> {
                    selectedIndex(state, payload)
                    val resDom = pastDomain(state, result, atTrail)
                    for (k in 1 until packedLongs(payload)) {
                        add(state.absenceLiteral(result, unpackLong(payload, k), atTrail, resDom))
                    }
                }
            }
        }

    // The value a selection reason starts with is the index it fixed.
    private fun ReasonLiterals.selectedIndex(state: PropagationState, payload: IntArray) {
        val root = state.rootDomains[idx]
        if (root.min != root.max) add(Lit.make(state.atomVarEq(idx, unpackLong(payload, 0)), false))
    }

    private fun pastDomain(state: PropagationState, v: Int, atTrail: Int): IntDomain =
        if (state.undoLogging) state.domainAt(v, atTrail) else state.intDomains[v]

    // Cell `a` and the result share no value: below their bounds' overlap the one with the higher least value
    // excludes everything, above it the one with the lower greatest value, and inside it each value is a hole.
    private fun ReasonLiterals.disjointAt(state: PropagationState, a: Int, atTrail: Int, atLevel: Int) {
        val da = pastDomain(state, a, atTrail)
        val dr = pastDomain(state, result, atTrail)
        val lo = maxOf(da.min, dr.min)
        val hi = minOf(da.max, dr.max)
        if (lo > hi) {
            // Separated by bounds: everything at most hi' sits in one, everything above it in the other.
            if (da.max < dr.min) {
                add(state.boundLiteral(a, false, da.max, atTrail, atLevel))
                add(state.boundLiteral(result, true, da.max + 1, atTrail, atLevel))
            } else {
                add(state.boundLiteral(result, false, dr.max, atTrail, atLevel))
                add(state.boundLiteral(a, true, dr.max + 1, atTrail, atLevel))
            }
            return
        }
        add(state.boundLiteral(if (da.min >= dr.min) a else result, true, lo, atTrail, atLevel))
        add(state.boundLiteral(if (da.max <= dr.max) a else result, false, hi, atTrail, atLevel))
        da.forEachHoleInRange(lo, hi) { k ->
            if (!state.inDomainAt(a, k, atTrail, da)) add(state.absenceLiteral(a, k, atTrail, da))
        }
        dr.forEachHoleInRange(lo, hi) { k ->
            if (state.inDomainAt(a, k, atTrail, da) && !state.inDomainAt(result, k, atTrail, dr)) {
                add(state.absenceLiteral(result, k, atTrail, dr))
            }
        }
    }

    // Each result value in `payload` lost every position: the index left it, or its cell lacks the value.
    // Historical domains at `atTrail` are resolved once per variable, and excluded index positions once overall.
    private fun ReasonLiterals.resultUnsupported(state: PropagationState, payload: IntArray, atTrail: Int) {
        val valueCount = packedLongs(payload)
        if (valueCount == 0) return
        val liveCells = collectIndexExclusionsAndLiveCells(state, atTrail)
        for (i in 0 until liveCells.size) {
            val absences = Absences(state, liveCells[i], atTrail, this)
            for (j in 0 until valueCount) absences.cite(unpackLong(payload, j))
        }
    }

    private fun ReasonLiterals.collectIndexExclusionsAndLiveCells(state: PropagationState, atTrail: Int): IntArrayList {
        val idxRoot = state.rootDomains[idx]
        val absences = Absences(state, idx, atTrail, this)
        val liveCells = IntArrayList()
        val seenCells = IntHashSet()
        for (pos in arr.indices) {
            val iv = indexOffset + pos.toLong()
            if (iv !in idxRoot) continue
            if (!state.inDomainAt(idx, iv, atTrail, absences.domain)) {
                absences.cite(iv)
            } else {
                val cell = arr[pos].toInt()
                if (seenCells.add(cell)) liveCells.add(cell)
            }
        }
        return liveCells
    }

    // Cites why values were out of `v` at `atTrail`, each of its bounds at most once.
    private inner class Absences(
        private val state: PropagationState,
        private val v: Int,
        private val atTrail: Int,
        private val out: ReasonLiterals,
    ) {
        val domain = pastDomain(state, v, atTrail)
        private var belowCited = false
        private var aboveCited = false

        fun cite(value: Long) {
            if (value !in state.rootDomains[v]) return
            if (state.undoLogging) {
                when {
                    value < domain.min -> if (belowCited) return else belowCited = true
                    value > domain.max -> if (aboveCited) return else aboveCited = true
                }
            }
            out.add(state.absenceLiteral(v, value, atTrail, domain))
        }
    }

    private fun ownDomain(state: PropagationState, v: Int): IntArray? =
        collectHoleAndBoundAntecedents(state, intArrayOf(v))

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        (if (arrIsVars) state.propagatorFailures[this] else constantConflictReason(state))
            ?: collectHoleAndBoundAntecedents(state, intVars)

    // Some position must be live in idx with its constant live in result, so the conflict cites, per position,
    // why it is not: idx's bound past it, its own hole, or its constant's absence from result. Null when a
    // position is still fully live, so the conflict lies elsewhere.
    private fun constantConflictReason(state: PropagationState): IntArray? {
        val idxDom = state.intDomains[idx]
        val resDom = state.intDomains[result]
        val idxRoot = state.rootDomains[idx]
        val resRoot = state.rootDomains[result]
        val reason = ReasonLiterals()
        // A hole the path never carved (a root or survivor restriction) is unconditional and needs no literal.
        for (pos in arr.indices) {
            val iv = indexOffset + pos.toLong()
            when {
                iv !in idxRoot -> Unit
                iv < idxDom.min -> reason.add(Lit.make(state.atomVarGe(idx, idxDom.min), false))
                iv > idxDom.max -> reason.add(Lit.make(state.atomVarLe(idx, idxDom.max), false))
                iv !in idxDom -> reason.add(state.absenceLiteral(idx, iv))
                arr[pos] in resDom -> return null
                arr[pos] in resRoot -> reason.add(state.absenceLiteral(result, arr[pos]))
            }
        }
        return reason.literals()
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val len = arr.size
        if (!state.tightenIntMin(idx, indexOffset.toLong())) return false
        if (!state.tightenIntMax(idx, indexOffset.toLong() + len - 1)) return false
        if (!arrIsVars) {
            val st = (state.refPayload[factorId] as? ElementConstState)
                ?: ElementConstState(state, idx, result, arr, indexOffset).also { state.refPayload[factorId] = it }
            return st.propagate(state)
        }
        // Draining a wake consumes its delta even on interruption. Only publish a completed scan.
        val previous = state.refPayload.set(factorId, null) as? ElementCache
        val idxDom = state.intDomains[idx]
        val cache = previous?.takeIf { it.indexDomain === idxDom } ?: ElementCache(idxDom)
        if (cache.resultDomain !== state.intDomains[result]) {
            state.clearIntEventDirtyVars(factorId)
        } else if (!cache.hasChangedCell(state, factorId)) {
            state.refPayload[factorId] = cache
            return true
        }
        if (!elementPropagateVarArray(state, cache)) return false
        // An index deduction can also change an aliased cell. Rebuild on the resulting wake.
        if (state.intDomains[idx] === idxDom) {
            cache.resultDomain = state.intDomains[result]
            state.refPayload[factorId] = cache
        }
        return true
    }

    // A tag, then `count` values as two words each, high first.
    private inline fun packed(tag: Int, count: Int, value: (Int) -> Long): IntArray = IntArray(1 + 2 * count) { word ->
        when {
            word == 0 -> tag
            word and 1 == 1 -> (value(word / 2) ushr 32).toInt()
            else -> value(word / 2 - 1).toInt()
        }
    }

    private fun packedLongs(payload: IntArray): Int = (payload.size - 1) / 2

    private fun unpackLong(payload: IntArray, k: Int): Long =
        (payload[1 + 2 * k].toLong() shl 32) or (payload[2 + 2 * k].toLong() and 0xFFFFFFFFL)

    // Applies one deduction under the reason `payload` states, which an undo log lets conflict analysis build later.
    // `own` cites what the deduced variable itself adds when the deduction empties it.
    private inline fun deduce(
        state: PropagationState,
        payload: () -> IntArray,
        own: ReasonLiterals.() -> Unit,
        prune: (IntArray?) -> Boolean,
    ): Boolean {
        val ant = when {
            state.currentLevel == 0 -> null
            state.undoLogging -> state.lazyReason(payload())
            else -> explained(state, payload(), state.undo.size, state.currentLevel).literals()
        }
        if (prune(ant)) return true
        val failure = explained(state, payload(), state.undo.size, state.currentLevel)
        failure.own()
        state.propagatorFailures[this] = failure.literals()
        return false
    }

    private inline fun deduceBound(
        state: PropagationState,
        v: Int,
        lower: Boolean,
        bound: Long,
        payload: () -> IntArray,
    ): Boolean {
        val d = state.intDomains[v]
        if (if (lower) bound <= d.min else bound >= d.max) return true
        val past = if (lower) bound - 1 else bound + 1
        return deduce(
            state,
            payload,
            own = { add(state.boundLiteral(v, !lower, past, state.undo.size, state.currentLevel)) },
        ) { ant -> if (lower) state.tightenIntMin(v, bound, ant) else state.tightenIntMax(v, bound, ant) }
    }

    // Visits the array positions the index can still select, walking whichever of the two is shorter.
    private inline fun forEachLivePosition(idxDom: IntDomain, visit: (Int) -> Unit) {
        val span = idxDom.spanOrNull(arr.size.toLong())
        if (span != null && span.size < arr.size) {
            span.forEachValue { iv -> visit((iv - indexOffset).toInt()) }
        } else {
            for (pos in arr.indices) if (indexOffset + pos.toLong() in idxDom) visit(pos)
        }
    }

    // Domains wider than the walk cap filter by bounds overlap only.
    private fun elementPropagateVarArray(state: PropagationState, cache: ElementCache): Boolean {
        state.propagatorFailures.remove(this)
        val len = arr.size
        val resultDom = state.intDomains[result]
        val idxDom = state.intDomains[idx]
        // Single pass over live index positions: partition into disjoint indices to exclude and surviving
        // positions while tracking the result's union bounds.
        val toExclude = cache.excludeBuf.also { it.clear() }
        val positions = state.activeIndices(len)
        var minCellMin = Long.MAX_VALUE
        var maxCellMax = Long.MIN_VALUE
        forEachLivePosition(idxDom) { pos ->
            state.checkFiniteWork()
            val cell = arr[pos].toInt()
            val cellDom = state.intDomains[cell]
            if (!elementDomainsIntersect(cellDom, resultDom, state)) {
                toExclude.add(pos)
            } else {
                cache.cellDomains.put(cell, cellDom)
                positions.add(pos)
                if (cellDom.min < minCellMin) minCellMin = cellDom.min
                if (cellDom.max > maxCellMax) maxCellMax = cellDom.max
            }
        }
        if (toExclude.size > 0) {
            for (i in 0 until toExclude.size) {
                state.checkFiniteWork()
                val cell = arr[toExclude[i]].toInt()
                val excluded = deduce(
                    state,
                    payload = { intArrayOf(REASON_DISJOINT, cell) },
                    own = { addAll(ownDomain(state, idx)) },
                ) { ant -> state.excludeIntValue(idx, indexOffset + toExclude[i].toLong(), ant) }
                if (!excluded) return false
            }
            if (cache.cellDomains.containsKey(idx) || idx == result) {
                minCellMin = Long.MAX_VALUE
                maxCellMax = Long.MIN_VALUE
                for (k in 0 until positions.size) {
                    state.checkFiniteWork()
                    val cellDom = state.intDomains[arr[positions[k]].toInt()]
                    if (cellDom.min < minCellMin) minCellMin = cellDom.min
                    if (cellDom.max > maxCellMax) maxCellMax = cellDom.max
                }
            }
        }
        if (positions.size == 0) {
            state.propagatorFailures[this] = ownDomain(state, idx) ?: IntArray(0)
            return false
        }

        // Tighten result bounds first using O(|liveCells|) bound literals before any per-value hole scan.
        if (!deduceBound(state, result, lower = true, minCellMin) { packed(REASON_RESULT_MIN, 1) { minCellMin } } ||
            !deduceBound(state, result, lower = false, maxCellMax) { packed(REASON_RESULT_MAX, 1) { maxCellMax } }
        ) {
            return false
        }
        if (!filterResultHoles(state, positions)) return false

        val d = state.intDomains[idx]
        if (d.min == d.max) {
            val pos = d.min - indexOffset
            val cell = arr[pos.toInt()].toInt()
            if (!filterSelectedCell(state, d.min, cell)) return false
            cache.cellDomains.put(cell, state.intDomains[cell])
        }
        return true
    }

    private fun filterResultHoles(state: PropagationState, positions: IntArrayList): Boolean {
        val tightenedRes = state.intDomains[result]
        // A wide result gets bounds filtering until it narrows enough to enumerate.
        val span = tightenedRes.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: return true
        for (k in 0 until positions.size) {
            state.checkFiniteWork()
            val cellDom = state.intDomains[arr[positions[k]].toInt()]
            if (cellDom.holeCount == 0L && cellDom.min <= tightenedRes.min && cellDom.max >= tightenedRes.max) {
                return true
            }
        }
        // Index by result ordinal: two adjacent candidates can be a whole signed word apart.
        val pending = PendingResults(state, span, tightenedRes.holeCount == 0L)
        for (k in 0 until positions.size) {
            state.checkFiniteWork()
            pending.cover(state.intDomains[arr[positions[k]].toInt()])
            if (pending.empty) return true
        }
        val ex = state.elementExclusions()
        pending.collect(ex)
        return deduce(
            state,
            payload = { packed(REASON_RESULT_HOLES, ex.size) { ex[it] } },
            own = { addAll(ownDomain(state, result)) },
        ) { ant -> state.excludeIntValues(result, ex.toLongArray(), ant) }
    }

    // Each covered ordinal points forward to the next candidate. Compress jumps across overlapping
    // cells, and skip gaps in a sparse cell by seeking directly to its next present value.
    private class PendingResults(
        private val state: PropagationState,
        span: IntSpan,
        private val contiguous: Boolean,
    ) {
        private val values = LongArray(span.size)
        private val next = IntArray(span.size + 1)
        private var remaining = span.size
        val empty: Boolean get() = remaining == 0

        init {
            var i = 0
            span.forEachValue {
                state.checkFiniteWork()
                values[i] = it
                next[i] = i
                i++
            }
            next[i] = i
        }

        private fun pendingFrom(start: Int): Int {
            var i = start
            while (next[i] != i) {
                state.checkFiniteWork()
                next[i] = next[next[i]]
                i = next[i]
            }
            return i
        }

        private fun atLeast(value: Long): Int = when {
            value <= values.first() -> 0
            value > values.last() -> values.size
            contiguous -> (value - values.first()).toInt()
            else -> partitionPoint(0, values.size) {
                state.checkFiniteWork()
                values[it] < value
            }
        }

        fun cover(cell: IntDomain) {
            var i = pendingFrom(atLeast(cell.min))
            while (i < values.size && values[i] <= cell.max) {
                state.checkFiniteWork()
                val support = cell.ceilingOrNull(values[i]) ?: return
                if (support == values[i]) {
                    remaining--
                    next[i] = pendingFrom(i + 1)
                    i = next[i]
                } else {
                    i = pendingFrom(atLeast(support))
                }
            }
        }

        fun collect(out: LongArrayList) {
            var i = pendingFrom(0)
            while (i < values.size) {
                state.checkFiniteWork()
                out.add(values[i])
                i = pendingFrom(i + 1)
            }
        }
    }

    private fun filterSelectedCell(state: PropagationState, idxVal: Long, sel: Int): Boolean {
        val resD = state.intDomains[result]
        val tightened =
            deduceBound(state, sel, lower = true, resD.min) {
                packed(REASON_SEL_MIN, 2) { if (it == 0) idxVal else resD.min }
            } && deduceBound(state, sel, lower = false, resD.max) {
                packed(REASON_SEL_MAX, 2) { if (it == 0) idxVal else resD.max }
            }
        if (!tightened) return false
        if (resD.holeCount == 0L) return true
        var selExclude: LongArrayList? = null
        state.intDomains[sel].spanOrNull(DEFAULT_DOMAIN_WALK_CAP)?.forEachValue { v ->
            state.checkFiniteWork()
            if (v !in resD) (selExclude ?: state.elementExclusions().also { selExclude = it }).add(v)
        }
        val ex = selExclude ?: return true
        return deduce(
            state,
            payload = { packed(REASON_SEL_HOLES, 1 + ex.size) { if (it == 0) idxVal else ex[it - 1] } },
            own = { addAll(ownDomain(state, sel)) },
        ) { ant -> state.excludeIntValues(sel, ex.toLongArray(), ant) }
    }

    private companion object {
        private const val REASON_DISJOINT = 1
        private const val REASON_RESULT_MIN = 2
        private const val REASON_RESULT_MAX = 3
        private const val REASON_RESULT_HOLES = 4
        private const val REASON_SEL_MIN = 5
        private const val REASON_SEL_MAX = 6
        private const val REASON_SEL_HOLES = 7
    }
}

internal fun elementDomainsIntersect(a: IntDomain, b: IntDomain, state: PropagationState? = null): Boolean {
    if (a.max < b.min || b.max < a.min) return false
    if (a.min == b.min || a.max == b.max) return true
    val earlier = if (a.min < b.min) a else b
    val later = if (a.min < b.min) b else a
    if (earlier.holeCount == 0L) return true
    // Past the walk cap, overlapping bounds count as an intersection: it can only leave an index unpruned.
    val left = a.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: return true
    val right = b.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: return true
    if (later.holeCount == 0L) return earlier.overlapsRange(later.min, later.max)
    val smaller = if (left.size <= right.size) left else right
    val larger = if (left.size <= right.size) b else a
    smaller.forEachValue {
        state?.checkFiniteWork()
        if (it in larger) return true
    }
    return false
}
