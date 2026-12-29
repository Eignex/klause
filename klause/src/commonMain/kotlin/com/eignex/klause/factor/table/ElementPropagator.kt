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
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.absenceLiteral
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.currentBoundLiteral
import com.eignex.klause.propagation.deductionReason
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.packedLong
import com.eignex.klause.propagation.packedLongCount
import com.eignex.klause.propagation.packedLongs
import com.eignex.klause.util.partitionPoint
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet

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
                    val bound = packedLong(payload, 0)
                    for (i in 0 until liveCells.size) {
                        add(state.boundLiteral(liveCells[i], tag == REASON_RESULT_MIN, bound, atTrail, atLevel))
                    }
                }

                REASON_RESULT_HOLES -> resultUnsupported(state, payload, atTrail)

                REASON_SEL_MIN, REASON_SEL_MAX -> {
                    selectedIndex(state, payload)
                    add(state.boundLiteral(result, tag == REASON_SEL_MIN, packedLong(payload, 1), atTrail, atLevel))
                }

                REASON_SEL_HOLES -> {
                    selectedIndex(state, payload)
                    val resDom = pastDomain(state, result, atTrail)
                    for (k in 1 until packedLongCount(payload)) {
                        add(state.absenceLiteral(result, packedLong(payload, k), atTrail, resDom))
                    }
                }
            }
        }

    // The value a selection reason starts with is the index it fixed.
    private fun ReasonLiterals.selectedIndex(state: PropagationState, payload: IntArray) {
        val root = state.rootDomains[idx]
        if (root.min != root.max) add(Lit.make(state.atomVarEq(idx, packedLong(payload, 0)), false))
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
        val valueCount = packedLongCount(payload)
        if (valueCount == 0) return
        val liveCells = collectIndexExclusionsAndLiveCells(state, atTrail)
        for (i in 0 until liveCells.size) {
            val absences = Absences(state, liveCells[i], atTrail, this)
            for (j in 0 until valueCount) absences.cite(packedLong(payload, j))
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
            if (state.inDomainAt(idx, iv, atTrail, absences.domain)) {
                val cell = arr[pos].toInt()
                if (seenCells.add(cell)) liveCells.add(cell)
            }
        }
        // A live alias already supplies the cell premise for every position selecting it.
        for (pos in arr.indices) {
            if (arr[pos].toInt() !in seenCells) absences.cite(indexOffset + pos.toLong())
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

        fun coveredByBound(value: Long): Boolean =
            (belowCited && value < domain.min) || (aboveCited && value > domain.max)

        fun cite(value: Long) {
            if (value !in state.rootDomains[v]) return
            when {
                value < domain.min -> if (!belowCited) {
                    belowCited = true
                    out.add(state.currentBoundLiteral(v, false, domain))
                }

                value > domain.max -> if (!aboveCited) {
                    aboveCited = true
                    out.add(state.currentBoundLiteral(v, true, domain))
                }

                else -> out.add(state.absenceLiteral(v, value, atTrail, domain))
            }
        }
    }

    private fun ownDomain(state: PropagationState, v: Int): IntArray? =
        collectHoleAndBoundAntecedents(state, intArrayOf(v))

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        (if (arrIsVars) state.failureReason else constantConflictReason(state))
            ?: collectHoleAndBoundAntecedents(state, intVars)

    // Inside the index bounds a missing constant covers all its positions, whereas an index hole
    // covers only one. Outside, one index bound suffices for every position still unexplained.
    private fun constantConflictReason(state: PropagationState): IntArray? {
        val idxDom = state.intDomains[idx]
        val resDom = state.intDomains[result]
        val idxRoot = state.rootDomains[idx]
        val resRoot = state.rootDomains[result]
        val reason = ReasonLiterals()
        val holes = LongHashSet()
        val absences = Absences(state, result, state.undo.size, reason)
        for (pos in arr.indices) {
            val iv = indexOffset + pos.toLong()
            val value = arr[pos]
            if (iv !in idxRoot || value !in resRoot || (idx == result && iv != value)) continue
            if (iv !in idxDom.min..idxDom.max) continue
            when {
                value !in resDom -> {
                    if (value !in resDom.min..resDom.max || holes.add(value)) absences.cite(value)
                }

                iv !in idxDom -> reason.add(state.absenceLiteral(idx, iv))
                else -> return null
            }
        }
        val indices = Absences(state, idx, state.undo.size, reason)
        for (pos in arr.indices) {
            val iv = indexOffset + pos.toLong()
            if (iv in idxDom.min..idxDom.max) continue
            val value = arr[pos]
            if (value !in resRoot || (idx == result && iv != value)) continue
            if (!absences.coveredByBound(value) && value !in holes) indices.cite(iv)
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
        val previous = state.refPayload.set(factorId, null)
        val scan = (previous as? Scan)?.takeIf { it.valid(state, factorId) }
            ?: startScan(state, factorId, previous as? ElementCache) ?: return true
        if (scan.steps.hasNext()) {
            scan.park(state)
            state.refPayload[factorId] = scan
            throw scan.steps.next()
        }
        if (!scan.feasible) return false
        // An index deduction can also change an aliased cell. Rebuild on the resulting wake.
        if (state.intDomains[idx] === scan.cache.indexDomain) {
            scan.cache.resultDomain = state.intDomains[result]
            state.refPayload[factorId] = scan.cache
        }
        return true
    }

    private fun startScan(state: PropagationState, factorId: Int, previous: ElementCache?): Scan? {
        val idxDom = state.intDomains[idx]
        val cache = previous?.takeIf { it.indexDomain === idxDom } ?: ElementCache(idxDom)
        if (cache.resultDomain !== state.intDomains[result]) {
            state.clearIntEventDirtyVars(factorId)
        } else if (!cache.hasChangedCell(state, factorId)) {
            state.refPayload[factorId] = cache
            return null
        }
        return Scan(state, cache)
    }

    // Only the invalidation flag goes on the trail. Completed scans release their buffers even on deep paths.
    private class Invalidation : Trailed {
        var retracted = false
        override fun restore() {
            retracted = true
        }
    }

    private inner class Scan(state: PropagationState, val cache: ElementCache) {
        var feasible = false
        val steps = iterator<FinitePropagationInterrupted> {
            feasible = state.withActiveIndices(arr.size) { positions ->
                elementPropagateVarArray(state, cache, positions)
            }
        }
        private var invalidation: Invalidation? = null
        private var trail = 0
        private var dirty = 0
        private var propagations = 0L
        private var level = 0

        fun park(state: PropagationState) {
            if (state.undoLogging && invalidation == null) {
                invalidation = Invalidation().also { state.logReversible(it) }
            }
            trail = state.undo.size
            dirty = state.dirtyInts.size
            propagations = state.propagations
            level = state.currentLevel
        }

        fun valid(state: PropagationState, factorId: Int): Boolean =
            invalidation?.retracted != true && trail == state.undo.size && level == state.currentLevel &&
                propagations == state.propagations && dirty == state.dirtyInts.size &&
                !state.hasIntEventDirtyVars(factorId)
    }

    // Only an unpaid visit needs a suspension frame.
    private suspend fun SequenceScope<FinitePropagationInterrupted>.charge(state: PropagationState) {
        val interruption = try {
            state.checkFiniteWork()
            return
        } catch (stop: FinitePropagationInterrupted) {
            stop
        }
        return resumeCharge(state, interruption)
    }

    private suspend fun SequenceScope<FinitePropagationInterrupted>.resumeCharge(
        state: PropagationState,
        interruption: FinitePropagationInterrupted,
    ) {
        yield(interruption)
        while (true) {
            try {
                state.checkFiniteWork()
                return
            } catch (stop: FinitePropagationInterrupted) {
                yield(stop)
            }
        }
    }

    // Applies one deduction under the reason `payload` states, which an undo log lets conflict analysis build later.
    // `own` cites what the deduced variable itself adds when the deduction empties it.
    private inline fun deduce(
        state: PropagationState,
        payload: () -> IntArray,
        own: ReasonLiterals.() -> Unit,
        prune: (IntArray?) -> Boolean,
    ): Boolean {
        val ant = state.deductionReason(payload) {
            explained(state, payload(), state.undo.size, state.currentLevel).literals()
        }
        if (prune(ant)) return true
        val failure = explained(state, payload(), state.undo.size, state.currentLevel)
        failure.own()
        state.failureReason = failure.literals()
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

    // Domains wider than the walk cap filter by bounds overlap only.
    private suspend fun SequenceScope<FinitePropagationInterrupted>.elementPropagateVarArray(
        state: PropagationState,
        cache: ElementCache,
        positions: IntArrayList,
    ): Boolean {
        val resultDom = state.intDomains[result]
        val idxDom = state.intDomains[idx]
        // Single pass over live index positions: partition into disjoint indices to exclude and surviving
        // positions while tracking the result's union bounds.
        val toExclude = cache.excludeBuf.also { it.clear() }
        var minCellMin = Long.MAX_VALUE
        var maxCellMax = Long.MIN_VALUE
        var index = idxDom.min
        while (true) {
            val pos = (index - indexOffset).toInt()
            charge(state)
            val cell = arr[pos].toInt()
            val cellDom = state.intDomains[cell]
            if (!elementDomainsIntersect(cellDom, resultDom) { charge(state) }) {
                toExclude.add(pos)
            } else {
                cache.cellDomains.put(cell, cellDom)
                positions.add(pos)
                if (cellDom.min < minCellMin) minCellMin = cellDom.min
                if (cellDom.max > maxCellMax) maxCellMax = cellDom.max
            }
            if (index == idxDom.max) break
            index = idxDom.higher(index)
        }
        if (toExclude.size > 0) {
            for (i in 0 until toExclude.size) {
                charge(state)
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
                    charge(state)
                    val cellDom = state.intDomains[arr[positions[k]].toInt()]
                    if (cellDom.min < minCellMin) minCellMin = cellDom.min
                    if (cellDom.max > maxCellMax) maxCellMax = cellDom.max
                }
            }
        }
        if (positions.size == 0) {
            state.failureReason = ownDomain(state, idx) ?: IntArray(0)
            return false
        }

        // Tighten result bounds first using O(|liveCells|) bound literals before any per-value hole scan.
        if (!deduceBound(state, result, lower = true, minCellMin) {
                packedLongs(REASON_RESULT_MIN, 1) { minCellMin }
            } || !deduceBound(state, result, lower = false, maxCellMax) {
                packedLongs(REASON_RESULT_MAX, 1) { maxCellMax }
            }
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

    private suspend fun SequenceScope<FinitePropagationInterrupted>.filterResultHoles(
        state: PropagationState,
        positions: IntArrayList,
    ): Boolean {
        val tightenedRes = state.intDomains[result]
        // A wide result gets bounds filtering until it narrows enough to enumerate.
        val span = tightenedRes.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: return true
        for (k in 0 until positions.size) {
            charge(state)
            val cellDom = state.intDomains[arr[positions[k]].toInt()]
            if (cellDom.holeCount == 0L && cellDom.min <= tightenedRes.min && cellDom.max >= tightenedRes.max) {
                return true
            }
        }
        // A covering interval needs none of the ordinal walk's suspension slots.
        return filterByCellUnion(state, positions, span, tightenedRes.holeCount == 0L)
    }

    private suspend fun SequenceScope<FinitePropagationInterrupted>.filterByCellUnion(
        state: PropagationState,
        positions: IntArrayList,
        span: IntSpan,
        contiguous: Boolean,
    ): Boolean {
        // Index by result ordinal: two adjacent candidates can be a whole signed word apart.
        val pending = PendingResults(span.size, contiguous)
        pending.initialize(span) { charge(state) }
        val seenCells = IntHashSet()
        for (k in 0 until positions.size) {
            charge(state)
            val cell = arr[positions[k]].toInt()
            if (!seenCells.add(cell)) continue
            pending.cover(state.intDomains[cell]) { charge(state) }
            if (pending.empty) return true
        }
        val ex = LongArrayList()
        pending.collect(ex) { charge(state) }
        return deduce(
            state,
            payload = { packedLongs(REASON_RESULT_HOLES, ex.size) { ex[it] } },
            own = { addAll(ownDomain(state, result)) },
        ) { ant -> state.excludeIntValues(result, ex.toLongArray(), ant) }
    }

    // Each covered ordinal points forward to the next candidate. Compress jumps across overlapping
    // cells, and skip gaps in a sparse cell by seeking directly to its next present value.
    private class PendingResults(size: Int, private val contiguous: Boolean) {
        private val values = LongArray(size)
        private val next = IntArray(size + 1)
        private var remaining = size
        val empty: Boolean get() = remaining == 0

        inline fun initialize(span: IntSpan, checkWork: () -> Unit) {
            var i = 0
            span.forEachValue {
                checkWork()
                values[i] = it
                next[i] = i
                i++
            }
            next[i] = i
        }

        private inline fun pendingFrom(start: Int, checkWork: () -> Unit): Int {
            var i = start
            while (next[i] != i) {
                checkWork()
                next[i] = next[next[i]]
                i = next[i]
            }
            return i
        }

        private inline fun atLeast(value: Long, checkWork: () -> Unit): Int = when {
            value <= values.first() -> 0
            value > values.last() -> values.size
            contiguous -> (value - values.first()).toInt()
            else -> partitionPoint(0, values.size) {
                checkWork()
                values[it] < value
            }
        }

        inline fun cover(cell: IntDomain, checkWork: () -> Unit) {
            var i = pendingFrom(atLeast(cell.min, checkWork), checkWork)
            while (i < values.size && values[i] <= cell.max) {
                checkWork()
                val support = cell.ceilingOrNull(values[i]) ?: return
                if (support == values[i]) {
                    remaining--
                    next[i] = pendingFrom(i + 1, checkWork)
                    i = next[i]
                } else {
                    i = pendingFrom(atLeast(support, checkWork), checkWork)
                }
            }
        }

        inline fun collect(out: LongArrayList, checkWork: () -> Unit) {
            var i = pendingFrom(0, checkWork)
            while (i < values.size) {
                checkWork()
                out.add(values[i])
                i = pendingFrom(i + 1, checkWork)
            }
        }
    }

    private suspend fun SequenceScope<FinitePropagationInterrupted>.filterSelectedCell(
        state: PropagationState,
        idxVal: Long,
        sel: Int,
    ): Boolean {
        val resD = state.intDomains[result]
        val tightened =
            deduceBound(state, sel, lower = true, resD.min) {
                packedLongs(REASON_SEL_MIN, 2) { if (it == 0) idxVal else resD.min }
            } && deduceBound(state, sel, lower = false, resD.max) {
                packedLongs(REASON_SEL_MAX, 2) { if (it == 0) idxVal else resD.max }
            }
        if (!tightened) return false
        if (resD.holeCount == 0L) return true
        var selExclude: LongArrayList? = null
        state.intDomains[sel].spanOrNull(DEFAULT_DOMAIN_WALK_CAP)?.forEachValue { v ->
            charge(state)
            if (v !in resD) (selExclude ?: LongArrayList().also { selExclude = it }).add(v)
        }
        val ex = selExclude ?: return true
        return deduce(
            state,
            payload = { packedLongs(REASON_SEL_HOLES, 1 + ex.size) { if (it == 0) idxVal else ex[it - 1] } },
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

internal inline fun elementDomainsIntersect(a: IntDomain, b: IntDomain, checkWork: () -> Unit = {}): Boolean {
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
        checkWork()
        if (it in larger) return true
    }
    return false
}
