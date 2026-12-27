package com.eignex.klause.factor.table

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.table.internals.ElementCache
import com.eignex.klause.factor.table.internals.ElementConstState
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.absenceLiteral
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap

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
            ReasonLiterals().apply { explainVarArray(state, payload, atTrail, atLevel) }.literals()
        } else {
            (state.refPayload[factorId] as ElementConstState).explain(state, payload, atTrail)
        }

    private fun ReasonLiterals.explainVarArray(
        state: PropagationState,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ) {
        when (payload[0]) {
            REASON_DISJOINT -> disjointAt(state, payload[1], atTrail, atLevel)
            REASON_RESULT_MIN -> resultBoundReason(state, unpackLong(payload, 1), lower = true, atTrail, atLevel)
            REASON_RESULT_MAX -> resultBoundReason(state, unpackLong(payload, 1), lower = false, atTrail, atLevel)
            REASON_RESULT_HOLES -> resultUnsupported(state, payload, start = 1, atTrail = atTrail)
            REASON_SEL_MIN -> selBoundReason(
                state,
                unpackLong(payload, 1),
                unpackLong(payload, 3),
                lower = true,
                atTrail,
                atLevel,
            )
            REASON_SEL_MAX -> selBoundReason(
                state,
                unpackLong(payload, 1),
                unpackLong(payload, 3),
                lower = false,
                atTrail,
                atLevel,
            )
            REASON_SEL_HOLES -> selHolesReason(state, payload, atTrail)
        }
    }

    // Cell `a` and the result share no value: below their bounds' overlap the one with the higher least value
    // excludes everything, above it the one with the lower greatest value, and inside it each value is a hole.
    private fun ReasonLiterals.disjointAt(state: PropagationState, a: Int, atTrail: Int, atLevel: Int) {
        val da = if (state.undoLogging) state.domainAt(a, atTrail) else state.intDomains[a]
        val dr = if (state.undoLogging) state.domainAt(result, atTrail) else state.intDomains[result]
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

    private fun ReasonLiterals.resultBoundReason(
        state: PropagationState,
        bound: Long,
        lower: Boolean,
        atTrail: Int,
        atLevel: Int,
    ) {
        val liveCells = collectIndexExclusionsAndLiveCells(state, atTrail)
        for (i in 0 until liveCells.size) {
            add(state.boundLiteral(liveCells[i], lower, bound, atTrail, atLevel))
        }
    }

    private fun ReasonLiterals.selBoundReason(
        state: PropagationState,
        idxVal: Long,
        bound: Long,
        lower: Boolean,
        atTrail: Int,
        atLevel: Int,
    ) {
        if (state.rootDomains[idx].min != state.rootDomains[idx].max) {
            add(Lit.make(state.atomVarEq(idx, idxVal), false))
        }
        add(state.boundLiteral(result, lower, bound, atTrail, atLevel))
    }

    private fun ReasonLiterals.selHolesReason(state: PropagationState, payload: IntArray, atTrail: Int) {
        val idxVal = unpackLong(payload, 1)
        if (state.rootDomains[idx].min != state.rootDomains[idx].max) {
            add(Lit.make(state.atomVarEq(idx, idxVal), false))
        }
        val resDom = if (state.undoLogging) state.domainAt(result, atTrail) else state.intDomains[result]
        var offset = 3
        while (offset + 1 < payload.size) {
            add(state.absenceLiteral(result, unpackLong(payload, offset), atTrail, resDom))
            offset += 2
        }
    }

    // Each result value in `payload` lost every position: the index left it, or its cell lacks the value.
    // Historical domains at `atTrail` are resolved once per variable, and excluded index positions once overall.
    private fun ReasonLiterals.resultUnsupported(
        state: PropagationState,
        payload: IntArray,
        start: Int,
        atTrail: Int,
    ) {
        val valueCount = (payload.size - start) / 2
        if (valueCount == 0) return
        val liveCells = collectIndexExclusionsAndLiveCells(state, atTrail)
        for (i in 0 until liveCells.size) {
            citeCellExclusions(state, liveCells[i], payload, start, valueCount, atTrail)
        }
    }

    private fun ReasonLiterals.collectIndexExclusionsAndLiveCells(state: PropagationState, atTrail: Int): IntArrayList {
        val logging = state.undoLogging
        val idxRoot = state.rootDomains[idx]
        val idxDom = if (logging) state.domainAt(idx, atTrail) else state.intDomains[idx]
        val idxMin = idxDom.min
        val idxMax = idxDom.max
        val liveCells = IntArrayList()
        val seenCells = IntHashSet()
        var belowCited = false
        var aboveCited = false
        for (pos in arr.indices) {
            val iv = indexOffset + pos.toLong()
            if (iv !in idxRoot) continue
            if (!state.inDomainAt(idx, iv, atTrail, idxDom)) {
                if (!logging) {
                    add(Lit.make(state.atomVarEq(idx, iv), true))
                } else if (iv < idxMin) {
                    if (!belowCited) {
                        belowCited = true
                        add(Lit.make(state.atomVarGe(idx, idxMin), false))
                    }
                } else if (iv > idxMax) {
                    if (!aboveCited) {
                        aboveCited = true
                        add(Lit.make(state.atomVarLe(idx, idxMax), false))
                    }
                } else {
                    add(state.exclusionLiteral(idx, iv, atTrail, idxDom))
                }
            } else {
                val cell = arr[pos].toInt()
                if (seenCells.add(cell)) liveCells.add(cell)
            }
        }
        return liveCells
    }

    private fun ReasonLiterals.citeCellExclusions(
        state: PropagationState,
        cell: Int,
        payload: IntArray,
        start: Int,
        valueCount: Int,
        atTrail: Int,
    ) {
        val logging = state.undoLogging
        val cellRoot = state.rootDomains[cell]
        val cellDom = if (logging) state.domainAt(cell, atTrail) else state.intDomains[cell]
        val cellMin = cellDom.min
        val cellMax = cellDom.max
        var belowCited = false
        var aboveCited = false
        for (j in 0 until valueCount) {
            val rv = unpackLong(payload, start + 2 * j)
            if (!logging) {
                if (rv in cellRoot) add(Lit.make(state.atomVarEq(cell, rv), true))
            } else if (rv < cellMin) {
                if (!belowCited && rv in cellRoot) {
                    belowCited = true
                    add(Lit.make(state.atomVarGe(cell, cellMin), false))
                }
            } else if (rv > cellMax) {
                if (!aboveCited && rv in cellRoot) {
                    aboveCited = true
                    add(Lit.make(state.atomVarLe(cell, cellMax), false))
                }
            } else if (rv in cellRoot) {
                add(state.exclusionLiteral(cell, rv, atTrail, cellDom))
            }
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
        val cache = (state.refPayload[factorId] as? ElementCache) ?: run {
            val firstPos = MutableIntIntMap(intVars.size)
            for (k in intVars.indices) {
                val vid = intVars[k]
                if (!firstPos.containsKey(vid)) firstPos.put(vid, k)
            }
            val keys = IntArrayList(firstPos.size)
            val values = IntArrayList(firstPos.size)
            firstPos.forEach { key, pos ->
                keys.add(key)
                values.add(pos)
            }
            val cellHead = MutableIntIntMap(len)
            val cellNext = IntArray(len) { -1 }
            for (pos in len - 1 downTo 0) {
                val vid = arr[pos].toInt()
                cellNext[pos] = cellHead.getOrDefault(vid, -1)
                cellHead.put(vid, pos)
            }
            val cellKeys = IntArrayList(cellHead.size)
            val cellHeads = IntArrayList(cellHead.size)
            cellHead.forEach { key, head ->
                cellKeys.add(key)
                cellHeads.add(head)
            }
            val fresh = ElementCache(
                arrayOfNulls(intVars.size),
                IntIntMap.build(keys.toIntArray(), values.toIntArray(), absent = -1),
                IntIntMap.build(cellKeys.toIntArray(), cellHeads.toIntArray(), absent = -1),
                cellNext,
            )
            state.refPayload[factorId] = fresh
            fresh
        }
        val changed = if (cache.cachedDoms[0] == null) {
            state.clearIntEventDirtyVars(factorId)
            true
        } else {
            val idxDom = state.intDomains[idx]
            state.anyIntEventDirtyVar(factorId) { vid -> isDirtyVarLive(state, cache, idxDom, vid) }
        }
        if (!changed) return true
        if (!elementPropagateVarArray(state, cache)) return false
        for (k in intVars.indices) cache.cachedDoms[k] = state.intDomains[intVars[k]]
        return true
    }

    private fun isDirtyVarLive(
        state: PropagationState,
        cache: ElementCache,
        idxDom: IntDomain,
        vid: Int,
    ): Boolean {
        val k = cache.posOf[vid]
        if (k < 0 || cache.cachedDoms[k] === state.intDomains[vid]) return false
        if (vid == idx || vid == result) return true
        var pos = cache.cellFirstPos[vid]
        while (pos >= 0) {
            if (indexOffset + pos.toLong() in idxDom) return true
            pos = cache.cellNextPos[pos]
        }
        return false
    }

    private fun taggedValuesPayload(tag: Int, values: LongArrayList): IntArray = IntArray(1 + 2 * values.size) { k ->
        if (k == 0) tag else packLongSlot(values[(k - 1) / 2], (k - 1) % 2)
    }

    private fun taggedSelHolesPayload(idxVal: Long, values: LongArrayList): IntArray =
        IntArray(3 + 2 * values.size) { k ->
            when (k) {
                0 -> REASON_SEL_HOLES
                1 -> (idxVal ushr 32).toInt()
                2 -> idxVal.toInt()
                else -> packLongSlot(values[(k - 3) / 2], (k - 3) % 2)
            }
        }

    private fun packLongSlot(value: Long, slot: Int): Int =
        if (slot == 0) (value ushr 32).toInt() else value.toInt()

    private fun unpackLong(payload: IntArray, offset: Int): Long =
        (payload[offset].toLong() shl 32) or (payload[offset + 1].toLong() and 0xFFFFFFFFL)

    // Domains wider than the walk cap filter by bounds overlap only.
    private fun elementPropagateVarArray(state: PropagationState, cache: ElementCache): Boolean {
        state.propagatorFailures.remove(this)
        val len = arr.size
        val atRoot = state.currentLevel == 0
        val resultDom = state.intDomains[result]
        val idxDom = state.intDomains[idx]
        // Single pass over live index positions: partition into disjoint indices to exclude and surviving
        // positions while tracking the result's union bounds.
        val toExclude = cache.excludeBuf.also { it.clear() }
        val positions = state.activeIndices(len)
        var minCellMin = Long.MAX_VALUE
        var maxCellMax = Long.MIN_VALUE
        val span = idxDom.spanOrNull(len.toLong())
        if (span != null && span.size < len) {
            span.forEachValue { iv ->
                val pos = (iv - indexOffset).toInt()
                val cellDom = state.intDomains[arr[pos].toInt()]
                if (!elementDomainsIntersect(cellDom, resultDom)) {
                    toExclude.add(pos)
                } else {
                    positions.add(pos)
                    if (cellDom.min < minCellMin) minCellMin = cellDom.min
                    if (cellDom.max > maxCellMax) maxCellMax = cellDom.max
                }
            }
        } else {
            for (pos in 0 until len) {
                val iv = indexOffset + pos.toLong()
                if (iv !in idxDom) continue
                val cellDom = state.intDomains[arr[pos].toInt()]
                if (!elementDomainsIntersect(cellDom, resultDom)) {
                    toExclude.add(pos)
                } else {
                    positions.add(pos)
                    if (cellDom.min < minCellMin) minCellMin = cellDom.min
                    if (cellDom.max > maxCellMax) maxCellMax = cellDom.max
                }
            }
        }
        if (toExclude.size > 0) {
            for (i in 0 until toExclude.size) {
                val cell = arr[toExclude[i]].toInt()
                val ant = when {
                    atRoot -> null
                    state.undoLogging -> state.lazyReason(intArrayOf(REASON_DISJOINT, cell))
                    else -> ReasonLiterals().apply {
                        disjointAt(state, cell, state.undo.size, state.currentLevel)
                    }.literals()
                }
                if (!state.excludeIntValue(idx, indexOffset + toExclude[i].toLong(), ant)) {
                    state.propagatorFailures[this] = ReasonLiterals().apply {
                        disjointAt(state, cell, state.undo.size, state.currentLevel)
                        addAll(ownDomain(state, idx))
                    }.literals()
                    return false
                }
            }
            if (cache.cellFirstPos[idx] >= 0 || idx == result) {
                minCellMin = Long.MAX_VALUE
                maxCellMax = Long.MIN_VALUE
                for (k in 0 until positions.size) {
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

        if (!filterResultBounds(state, minCellMin, maxCellMax, atRoot)) return false
        if (!filterResultHoles(state, positions, atRoot)) return false

        val d = state.intDomains[idx]
        if (d.min == d.max) {
            val pos = d.min - indexOffset
            if (pos in 0 until len && !filterSelectedCell(state, d.min, arr[pos.toInt()].toInt(), atRoot)) {
                return false
            }
        }
        return true
    }

    // Tighten result bounds first using O(|liveCells|) bound literals before any per-value hole scan.
    private fun filterResultBounds(
        state: PropagationState,
        minCellMin: Long,
        maxCellMax: Long,
        atRoot: Boolean,
    ): Boolean {
        if (minCellMin > state.intDomains[result].min) {
            val ant = when {
                atRoot -> null
                state.undoLogging -> state.lazyReason(
                    intArrayOf(REASON_RESULT_MIN, (minCellMin ushr 32).toInt(), minCellMin.toInt()),
                )
                else -> ReasonLiterals().apply {
                    resultBoundReason(state, minCellMin, lower = true, state.undo.size, state.currentLevel)
                }.literals()
            }
            if (!state.tightenIntMin(result, minCellMin, ant)) {
                state.propagatorFailures[this] = ReasonLiterals().apply {
                    resultBoundReason(state, minCellMin, lower = true, state.undo.size, state.currentLevel)
                    add(state.boundLiteral(result, false, minCellMin - 1, state.undo.size, state.currentLevel))
                }.literals()
                return false
            }
        }
        if (maxCellMax < state.intDomains[result].max) {
            val ant = when {
                atRoot -> null
                state.undoLogging -> state.lazyReason(
                    intArrayOf(REASON_RESULT_MAX, (maxCellMax ushr 32).toInt(), maxCellMax.toInt()),
                )
                else -> ReasonLiterals().apply {
                    resultBoundReason(state, maxCellMax, lower = false, state.undo.size, state.currentLevel)
                }.literals()
            }
            if (!state.tightenIntMax(result, maxCellMax, ant)) {
                state.propagatorFailures[this] = ReasonLiterals().apply {
                    resultBoundReason(state, maxCellMax, lower = false, state.undo.size, state.currentLevel)
                    add(state.boundLiteral(result, true, maxCellMax + 1, state.undo.size, state.currentLevel))
                }.literals()
                return false
            }
        }
        return true
    }

    private fun filterResultHoles(state: PropagationState, positions: IntArrayList, atRoot: Boolean): Boolean {
        val tightenedRes = state.intDomains[result]
        for (k in 0 until positions.size) {
            val cellDom = state.intDomains[arr[positions[k]].toInt()]
            if (cellDom.holeCount == 0L && cellDom.min <= tightenedRes.min && cellDom.max >= tightenedRes.max) {
                return true
            }
        }
        var resExclude: LongArrayList? = null
        // Skipping a domain past the walk cap is sound: the scan resumes once it narrows, and leaves are singletons.
        tightenedRes.spanOrNull(DEFAULT_DOMAIN_WALK_CAP)?.forEachValue { rv ->
            for (k in 0 until positions.size) {
                if (rv in state.intDomains[arr[positions[k]].toInt()]) return@forEachValue
            }
            (resExclude ?: state.elementExclusions().also { resExclude = it }).add(rv)
        }
        val ex = resExclude ?: return true
        val payload = if (atRoot) null else taggedValuesPayload(REASON_RESULT_HOLES, ex)
        val ant = when {
            payload == null -> null
            state.undoLogging -> state.lazyReason(payload)
            else -> ReasonLiterals().apply {
                resultUnsupported(state, payload, start = 1, atTrail = state.undo.size)
            }.literals()
        }
        if (!state.excludeIntValues(result, ex.toLongArray(), ant)) {
            state.propagatorFailures[this] = ReasonLiterals().apply {
                resultUnsupported(
                    state,
                    payload ?: taggedValuesPayload(REASON_RESULT_HOLES, ex),
                    start = 1,
                    atTrail = state.undo.size,
                )
                addAll(ownDomain(state, result))
            }.literals()
            return false
        }
        return true
    }

    private fun filterSelectedCell(state: PropagationState, idxVal: Long, sel: Int, atRoot: Boolean): Boolean {
        val resD = state.intDomains[result]
        if (resD.min > state.intDomains[sel].min) {
            val bound = resD.min
            val ant = when {
                atRoot -> null
                state.undoLogging -> state.lazyReason(
                    intArrayOf(
                        REASON_SEL_MIN,
                        (idxVal ushr 32).toInt(),
                        idxVal.toInt(),
                        (bound ushr 32).toInt(),
                        bound.toInt(),
                    ),
                )
                else -> ReasonLiterals().apply {
                    selBoundReason(state, idxVal, bound, lower = true, state.undo.size, state.currentLevel)
                }.literals()
            }
            if (!state.tightenIntMin(sel, bound, ant)) {
                state.propagatorFailures[this] = ReasonLiterals().apply {
                    selBoundReason(state, idxVal, bound, lower = true, state.undo.size, state.currentLevel)
                    add(state.boundLiteral(sel, false, bound - 1, state.undo.size, state.currentLevel))
                }.literals()
                return false
            }
        }
        if (resD.max < state.intDomains[sel].max) {
            val bound = resD.max
            val ant = when {
                atRoot -> null
                state.undoLogging -> state.lazyReason(
                    intArrayOf(
                        REASON_SEL_MAX,
                        (idxVal ushr 32).toInt(),
                        idxVal.toInt(),
                        (bound ushr 32).toInt(),
                        bound.toInt(),
                    ),
                )
                else -> ReasonLiterals().apply {
                    selBoundReason(state, idxVal, bound, lower = false, state.undo.size, state.currentLevel)
                }.literals()
            }
            if (!state.tightenIntMax(sel, bound, ant)) {
                state.propagatorFailures[this] = ReasonLiterals().apply {
                    selBoundReason(state, idxVal, bound, lower = false, state.undo.size, state.currentLevel)
                    add(state.boundLiteral(sel, true, bound + 1, state.undo.size, state.currentLevel))
                }.literals()
                return false
            }
        }
        if (resD.holeCount == 0L) return true
        var selExclude: LongArrayList? = null
        state.intDomains[sel].spanOrNull(DEFAULT_DOMAIN_WALK_CAP)?.forEachValue { v ->
            if (v !in resD) (selExclude ?: state.elementExclusions().also { selExclude = it }).add(v)
        }
        val ex = selExclude ?: return true
        val payload = if (atRoot) null else taggedSelHolesPayload(idxVal, ex)
        val ant = when {
            payload == null -> null
            state.undoLogging -> state.lazyReason(payload)
            else -> ReasonLiterals().apply {
                selHolesReason(state, payload, state.undo.size)
            }.literals()
        }
        if (!state.excludeIntValues(sel, ex.toLongArray(), ant)) {
            state.propagatorFailures[this] = ReasonLiterals().apply {
                selHolesReason(state, payload ?: taggedSelHolesPayload(idxVal, ex), state.undo.size)
                addAll(ownDomain(state, sel))
            }.literals()
            return false
        }
        return true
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

internal fun elementDomainsIntersect(a: IntDomain, b: IntDomain): Boolean {
    if (a.max < b.min || b.max < a.min) return false
    // Past the walk cap, overlapping bounds count as an intersection: it can only leave an index unpruned.
    val left = a.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: return true
    val right = b.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: return true
    val smaller = if (left.size <= right.size) left else right
    val larger = if (left.size <= right.size) b else a
    smaller.forEachValue { if (it in larger) return true }
    return false
}
