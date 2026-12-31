package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.factor.global.internals.REGIN_DETOUR_MAX_PROBES
import com.eignex.klause.factor.global.internals.REGIN_FAST_REPAIR_MAX_EXPOSED
import com.eignex.klause.factor.global.internals.REGIN_FAST_SCC_DIRECT_PROBE_RATIO
import com.eignex.klause.factor.global.internals.REGIN_RETAINED_DIRTY_NODES
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachRemovedValue
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.singleWordMaskAt
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

/*
 * Reversible matching GAC for alldifferent. ReginIncrementalState keeps the maximum
 * matching and canonical SCC labels on the undo trail; forward fires patch SCC components
 * touched by domain removals, and backtracking restores them in O(changes).
 *
 * Variable i is node i; value-id j is node n + j in the cache's grow-only value universe.
 * Each SCC is labelled by its minimum node id, avoiding reversible writes to unchanged components.
 */

// Same contract as reginFilter: null at the GAC fixpoint, else the Hall-violator variable ids.
// `fixedExcluded` promises that every singleton's value has already been removed from every non-singleton peer.
@Suppress("LongParameterList")
internal fun reginIncremental(
    state: PropagationState,
    vars: IntArray,
    cache: ReginCache,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
    fixedExcluded: Boolean = false,
): IntArray? {
    val pending = cache.resumeCuts(state, vars, premises)
    val inc: ReginIncrementalState
    val conflict = if (pending != null) {
        inc = pending.inc
        try {
            pending.advance(state, mirror).also { outcome ->
                cache.clearPendingCuts()
                if (outcome == null) inc.labelsValid.set(pending.restoreLabelsValid)
            }
        } catch (interrupted: FinitePropagationInterrupted) {
            pending.captureDomains(state)
            throw interrupted
        }
    } else {
        val existing = cache.existingIncremental(vars)
        if (existing != null && !existing.aliased &&
            tryFastIncremental(state, cache, existing, fixedExcluded)
        ) {
            for (i in vars.indices) {
                val cur = state.intDomains[vars[i]]
                if (existing.domRef[i].value !== cur) existing.domRef[i].set(cur)
            }
            cache.recordFixpoint(state, vars)
            cache.finish()
            return null
        }
        // Assign every live id before sizing the reversible matching, in variable and value order.
        val valuesPerVar = cache.valuesPerVar(state, vars)
        inc = cache.incrementalForKnownValues(state, vars)
        if (inc.valid.value == 0) {
            reginRebuild(state, cache, inc, valuesPerVar, premises, mirror, fixedExcluded)
        } else {
            reginDelta(state, cache, inc, valuesPerVar, premises, mirror, fixedExcluded)
        }
    }
    if (conflict == null) {
        // With aliased operands a cut in one row may also remove a supported edge in another.
        if (cache.aliasesChanged(state)) {
            inc.valid.set(0)
        } else {
            inc.valid.set(1)
            for (i in vars.indices) inc.domRef[i].set(state.intDomains[vars[i]])
            cache.recordFixpoint(state, vars)
        }
    }
    cache.finish()
    return conflict
}

// On the first fire and after a backtrack or domain widening that invalidated the incremental state.
@Suppress("LongParameterList")
private fun reginRebuild(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
    fixedExcluded: Boolean,
): IntArray? {
    if (inc.valueCap < inc.n) return inc.hallVars
    val matching = cache.matching ?: seedMatching(inc, valuesPerVar, cache.seed).also { cache.matching = it }
    if (matching.advance(state) != inc.n) return matching.hall(inc.hallVars)
    for (i in inc.vars.indices) inc.matchVar[i] = matching.matchVar[i]
    for (j in 0 until inc.valueCap) inc.matchVal[j] = matching.matchVal[j]
    return reginSccReachPrune(state, cache, inc, valuesPerVar, null, premises, mirror, fixedExcluded)
}

private fun seedMatching(inc: ReginIncrementalState, rows: Array<IntArray>, seed: IntArray?): ReginMatching {
    val matchVar = IntArray(inc.n) { -1 }
    val matchVal = IntArray(inc.valueCap) { -1 }
    for (i in inc.vars.indices) {
        val j = seed?.getOrNull(i) ?: inc.matchVar[i]
        if (j >= 0 && matchVal[j] == -1 && j in rows[i]) {
            matchVar[i] = j
            matchVal[j] = i
        }
    }
    return ReginMatching(inc.n, rows, matchVar, matchVal)
}

// Fast reachability-preservation check run before rebuilding row arrays: if no domain widened, no matched
// edge broke, and every deleted unmatched edge `(i, v)` retains a surviving detour `i -> w -> j -> v` (or a
// surviving free value when `v` itself is free), then SCCs, free-reachability, and the GAC fixpoint all hold.
private fun tryFastPreservedDelta(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
): Boolean {
    val vars = inc.vars
    val n = inc.n
    for (i in 0 until n) {
        val prev = inc.domRef[i].value ?: return false
        val cur = state.intDomains[vars[i]]
        if (cur === prev) continue
        val matchedId = inc.matchVar[i]
        if (matchedId < 0) return false
        state.checkFiniteWork()
        val preserved = prev.forEachRemovedValue(cur) { v ->
            state.checkFiniteWork()
            val vid = cache.findId(i, v)
            vid in 0 until inc.valueCap && vid != matchedId && hasDetourDirect(inc, state, cache, i, vid)
        }
        if (!preserved) return false
    }
    return true
}

// Probes up to REGIN_DETOUR_MAX_PROBES surviving values of variable `i` directly against live domains in O(1) per
// probe to verify a surviving path `i -> w -> j -> v` (or an alternate free value when `v` is free).
private fun hasDetourDirect(
    inc: ReginIncrementalState,
    state: PropagationState,
    cache: ReginCache,
    i: Int,
    vid: Int,
): Boolean {
    val curI = state.intDomains[inc.vars[i]]
    val isFree = inc.matchVal[vid] < 0
    var probes = 0
    curI.values.forEachValue { rawW ->
        state.checkFiniteWork()
        val w = cache.findId(i, rawW)
        if (w in 0 until inc.valueCap) {
            val j = inc.matchVal[w]
            if (j < 0) {
                if (isFree) return true
            } else if (j != i) {
                val targetVal = cache.sourceValueForRowOrNull(j, vid)
                if (targetVal != null && targetVal in state.intDomains[inc.vars[j]]) return true
            }
        }
        if (++probes >= REGIN_DETOUR_MAX_PROBES) return false
    }
    return false
}

// Provisional matching update over a few exposed variables (and optional 2-hop relay variables).
// Every `vars[0 until size]` and `newMatch[0 until size]` are distinct, and every `newMatch[k]` was either
// originally free or previously held by a variable in `vars[0 until size]`. Mutates `inc` only on `commit`.
private class FastMatchOverlay(val vars: IntArray, val newMatch: IntArray, var size: Int) {
    fun holderOf(inc: ReginIncrementalState, vid: Int): Int {
        var holder = inc.matchVal[vid]
        for (k in 0 until size) {
            if (newMatch[k] == vid) return vars[k]
            if (holder == vars[k]) holder = -1
        }
        return holder
    }

    fun matchOf(inc: ReginIncrementalState, u: Int): Int {
        for (k in 0 until size) if (vars[k] == u) return newMatch[k]
        return inc.matchVar[u]
    }

    fun isReassigned(u: Int): Boolean {
        for (k in 0 until size) if (vars[k] == u) return true
        return false
    }

    fun isClaimed(vid: Int): Boolean {
        for (k in 0 until size) if (newMatch[k] == vid) return true
        return false
    }

    fun commit(inc: ReginIncrementalState) {
        for (k in 0 until size) inc.matchVal[inc.matchVar[vars[k]]] = -1
        for (k in 0 until size) {
            val u = vars[k]
            val w = newMatch[k]
            inc.matchVar[u] = w
            inc.matchVal[w] = u
        }
    }
}

// Dispatches the cheapest pre-row GAC fixpoint proof: single-word bitmask proof for compact permutations (`n <= 64`),
// then reachability-preserving unmatched deletions, then general direct fixpoint proofs.
private fun tryFastIncremental(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
    fixedExcluded: Boolean,
): Boolean {
    if (fixedExcluded && inc.valueCap == inc.n) {
        val map = cache.wordMapOrNull(inc.n)
        if (map != null) {
            return tryFastWordPermutation(state, cache, inc, map) || tryFastPreservedDelta(state, cache, inc)
        }
    }
    return tryFastPreservedDelta(state, cache, inc) || (fixedExcluded && tryFastFixpoint(state, cache, inc))
}

// Single-word bitmask GAC fixpoint proof for permutation AllDifferent (`valueCap == n <= 64`, `fixedExcluded == true`,
// value universe within a 64-integer window). Verifies/repairs up to REGIN_FAST_REPAIR_MAX_EXPOSED broken matches and
// proves exact forward + two-pass reverse reachability with bitwise operations, skipping `forEachValue` and row builds.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun tryFastWordPermutation(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
    map: ReginWordMap,
): Boolean {
    state.finiteWork.check()
    val n = inc.n
    val vars = inc.vars
    val base = map.base
    val invalidBits = map.validBits.inv()
    val vidToBit = map.vidToBit
    val scratch = state.dirtyScratch(inc.total)
    val masks = scratch?.wordMasks ?: LongArray(n)
    val exposed = scratch?.exposedVars?.also { it.clear() } ?: IntArrayList()
    var unfixedCount = 0
    var minUnfixed = -1
    var hub = -1
    var hubSize = Int.MAX_VALUE
    for (i in 0 until n) {
        val prev = inc.domRef[i].value ?: return false
        val cur = state.intDomains[vars[i]]
        val mask = cur.singleWordMaskAt(base)
        if (mask == 0L || (mask and invalidBits) != 0L) return false
        if (cur !== prev && (cur.min < prev.min || cur.max > prev.max)) return false
        masks[i] = mask
        val m = inc.matchVar[i]
        if (m !in 0 until n) return false
        if ((mask and (1L shl vidToBit[m])) == 0L) {
            exposed.add(i)
            if (exposed.size > REGIN_FAST_REPAIR_MAX_EXPOSED) return false
        }
        if ((mask and (mask - 1L)) != 0L) {
            if (minUnfixed < 0) minUnfixed = i
            unfixedCount++
            val sz = mask.countOneBits()
            if (sz < hubSize) {
                hubSize = sz
                hub = i
            }
        }
    }
    val overlay = if (exposed.size > 0) {
        buildFastWordOverlay(inc, map, masks, exposed) ?: return false
    } else {
        null
    }
    if (unfixedCount == 0) {
        overlay?.commit(inc)
        writePermutationSccLabels(state, inc, minUnfixed = -1)
        cache.fastPathHits++
        return true
    }
    if (unfixedCount == 1) return false
    val queue = scratch?.bfsQueue ?: IntArray(n)
    if (!wordSingleSccHolds(state, inc, map, masks, hub, unfixedCount, queue, overlay)) return false
    overlay?.commit(inc)
    writePermutationSccLabels(state, inc, minUnfixed)
    cache.fastPathHits++
    return true
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
private fun wordSingleSccHolds(
    state: PropagationState,
    inc: ReginIncrementalState,
    map: ReginWordMap,
    masks: LongArray,
    hub: Int,
    unfixedCount: Int,
    queue: IntArray,
    overlay: FastMatchOverlay?,
): Boolean {
    val n = inc.n
    val bitToVid = map.bitToVid
    val vidToBit = map.vidToBit
    var unreachedBits = 0L
    for (i in 0 until n) {
        if (i != hub && (masks[i] and (masks[i] - 1L)) != 0L) {
            val m = overlay?.matchOf(inc, i) ?: inc.matchVar[i]
            unreachedBits = unreachedBits or (1L shl vidToBit[m])
        }
    }
    queue[0] = hub
    var head = 0
    var tail = 1
    while (head < tail && unreachedBits != 0L) {
        state.finiteWork.check()
        val u = queue[head++]
        var hits = masks[u] and unreachedBits
        unreachedBits = unreachedBits and hits.inv()
        while (hits != 0L) {
            val bit = hits.countTrailingZeroBits()
            hits = hits and (hits - 1L)
            val vid = bitToVid[bit]
            queue[tail++] = overlay?.holderOf(inc, vid) ?: inc.matchVal[vid]
        }
    }
    if (unreachedBits != 0L) return false

    val hubMatch = overlay?.matchOf(inc, hub) ?: inc.matchVar[hub]
    var revReachedBits = 1L shl vidToBit[hubMatch]
    var remaining = unfixedCount - 1
    var lastUnknown = -1
    for (i in 0 until n) {
        if (i == hub || (masks[i] and (masks[i] - 1L)) == 0L) continue
        if ((masks[i] and revReachedBits) != 0L) {
            val m = overlay?.matchOf(inc, i) ?: inc.matchVar[i]
            revReachedBits = revReachedBits or (1L shl vidToBit[m])
            remaining--
        } else {
            lastUnknown = i
        }
    }
    if (remaining == 0) return true
    for (i in lastUnknown downTo 0) {
        if (i == hub || (masks[i] and (masks[i] - 1L)) == 0L) continue
        val m = overlay?.matchOf(inc, i) ?: inc.matchVar[i]
        val mBit = 1L shl vidToBit[m]
        if ((revReachedBits and mBit) != 0L) continue
        if ((masks[i] and revReachedBits) == 0L) return false
        revReachedBits = revReachedBits or mBit
    }
    return true
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun buildFastWordOverlay(
    inc: ReginIncrementalState,
    map: ReginWordMap,
    masks: LongArray,
    exposed: IntArrayList,
): FastMatchOverlay? {
    val bitToVid = map.bitToVid
    val vidToBit = map.vidToBit
    val count = exposed.size
    val vars = IntArray(count * 2)
    val newMatch = IntArray(count * 2) { -1 }
    var w = 0
    for (k in 0 until count) {
        val u = exposed[k]
        if ((masks[u] and (masks[u] - 1L)) == 0L) vars[w++] = u
    }
    for (k in 0 until count) {
        val u = exposed[k]
        if ((masks[u] and (masks[u] - 1L)) != 0L) vars[w++] = u
    }
    var freedBits = 0L
    for (k in 0 until count) freedBits = freedBits or (1L shl vidToBit[inc.matchVar[vars[k]]])
    val overlay = FastMatchOverlay(vars, newMatch, count)
    for (k in 0 until count) {
        val u = vars[k]
        val domMask = masks[u]
        val direct = domMask and freedBits
        if (direct != 0L) {
            val bit = direct.countTrailingZeroBits()
            overlay.newMatch[k] = bitToVid[bit]
            freedBits = freedBits and (1L shl bit).inv()
            continue
        }
        var cand = domMask and freedBits.inv()
        var found = false
        while (cand != 0L) {
            val bit = cand.countTrailingZeroBits()
            cand = cand and (cand - 1L)
            val vid = bitToVid[bit]
            if (overlay.isClaimed(vid)) continue
            val holder = overlay.holderOf(inc, vid)
            if (holder < 0 || overlay.isReassigned(holder)) continue
            val holderMask = masks[holder]
            if ((holderMask and (holderMask - 1L)) == 0L) continue
            val relay = holderMask and freedBits
            if (relay != 0L) {
                val fvBit = relay.countTrailingZeroBits()
                overlay.newMatch[k] = vid
                val slot = overlay.size++
                overlay.vars[slot] = holder
                overlay.newMatch[slot] = bitToVid[fvBit]
                freedBits = freedBits and (1L shl fvBit).inv()
                found = true
                break
            }
        }
        if (!found) return null
    }
    return overlay
}

// Fast GAC fixpoint proof when all singleton values were already excluded from peers:
// verifies (or O(1)-repairs up to REGIN_FAST_REPAIR_MAX_EXPOSED) the matching against live domains, then proves
// either free-reachability (`valueCap > n`) or a single unfixed SCC (`valueCap == n`, permutation case) directly
// over live domains, skipping row allocation, graph orientation, and Tarjan SCC. Mutates `inc` only on success.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
private fun tryFastFixpoint(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
): Boolean {
    val n = inc.n
    if (inc.valueCap < n) return false
    val vars = inc.vars
    val scratch = state.dirtyScratch(inc.total)
    val exposed = scratch?.exposedVars?.also { it.clear() } ?: IntArrayList()
    var unfixedCount = 0
    var minUnfixed = -1
    var hub = -1
    var hubSize = Long.MAX_VALUE
    for (i in 0 until n) {
        state.checkFiniteWork()
        val prev = inc.domRef[i].value ?: return false
        val cur = state.intDomains[vars[i]]
        if (cur !== prev && (cur.min < prev.min || cur.max > prev.max)) return false
        val m = inc.matchVar[i]
        if (m !in 0 until inc.valueCap) return false
        val src = cache.sourceValueForRowOrNull(i, m) ?: return false
        if (src !in cur) {
            exposed.add(i)
            if (exposed.size > REGIN_FAST_REPAIR_MAX_EXPOSED) return false
        }
        if (!cur.isFixed) {
            if (minUnfixed < 0) minUnfixed = i
            unfixedCount++
            // Smallest unfixed domain is inside any small Hall set, failing fast on split graphs.
            val size = cur.valueCount
            if (size < hubSize) {
                hubSize = size
                hub = i
            }
        }
    }
    val overlay = if (exposed.size > 0) {
        state.buildFastMatchOverlay(cache, inc, exposed) ?: return false
    } else {
        null
    }
    if (unfixedCount == 0) {
        overlay?.commit(inc)
        if (inc.valueCap == n) {
            writePermutationSccLabels(state, inc, minUnfixed = -1)
        } else {
            inc.labelsValid.set(0)
        }
        cache.fastPathHits++
        return true
    }
    val reached = scratch?.visited ?: GenerationMarks(n)
    if (inc.valueCap > n) {
        if (!state.allReachFreeDirect(cache, inc, reached, overlay)) return false
        overlay?.commit(inc)
        inc.labelsValid.set(0)
        cache.fastPathHits++
        return true
    }
    if (unfixedCount == 1) return false
    val queue = scratch?.bfsQueue ?: IntArray(n)
    if (!state.allInSingleSccDirect(cache, inc, hub, unfixedCount, reached, queue, overlay)) return false
    overlay?.commit(inc)
    writePermutationSccLabels(state, inc, minUnfixed)
    cache.fastPathHits++
    return true
}

// Writes exact canonical min-node SCC labels for a single-SCC permutation: each fixed variable forms its own
// 2-node SCC `{i, n + M[i]}` labelled `i`, and all unfixed variables share `minUnfixed`. Unchanged slots are no-ops.
private fun writePermutationSccLabels(state: PropagationState, inc: ReginIncrementalState, minUnfixed: Int) {
    val n = inc.n
    val vars = inc.vars
    for (i in 0 until n) {
        val label = if (state.intDomains[vars[i]].isFixed) i else minUnfixed
        inc.sccId[i] = label
        inc.sccId[n + inc.matchVar[i]] = label
    }
    inc.labelsValid.set(1)
}

private fun PropagationState.allReachFreeDirect(
    cache: ReginCache,
    inc: ReginIncrementalState,
    reached: GenerationMarks,
    overlay: FastMatchOverlay?,
): Boolean {
    val n = inc.n
    val vars = inc.vars
    reached.clear()
    var lastUnknown = -1
    for (i in 0 until n) {
        if (intDomains[vars[i]].isFixed) continue
        if (reachesFreeDirect(cache, inc, i, reached, overlay)) reached.add(i) else lastUnknown = i
    }
    for (i in lastUnknown downTo 0) {
        if (intDomains[vars[i]].isFixed || i in reached) continue
        if (!reachesFreeDirect(cache, inc, i, reached, overlay)) return false
        reached.add(i)
    }
    return true
}

// Permutation (`valueCap == n`, `fixedExcluded == true`) GAC fixpoint proof: every fixed variable is an isolated
// 2-node SCC, so mutual reachability between `hub` and every unfixed variable in the contracted matching graph
// (`i -> j` iff `M[j] in dom(i)`) puts all unfixed variables in one SCC and certifies every edge.
@Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
private fun PropagationState.allInSingleSccDirect(
    cache: ReginCache,
    inc: ReginIncrementalState,
    hub: Int,
    unfixedCount: Int,
    reached: GenerationMarks,
    queue: IntArray,
    overlay: FastMatchOverlay?,
): Boolean {
    if (!forwardReachesAllUnfixed(cache, inc, hub, unfixedCount, reached, queue, overlay)) return false
    val n = inc.n
    val vars = inc.vars
    val hubMatch = overlay?.matchOf(inc, hub) ?: inc.matchVar[hub]
    reached.clear()
    reached.add(hub)
    var remaining = unfixedCount - 1
    var lastUnknown = -1
    // Direct O(1) pass marks every variable with a 1-hop edge into `hub` before any domain iteration.
    for (i in 0 until n) {
        if (i == hub || intDomains[vars[i]].isFixed) continue
        finiteWork.check()
        val src = cache.sourceValueForRowOrNull(i, hubMatch)
        if (src != null && src in intDomains[vars[i]]) {
            reached.add(i)
            remaining--
        } else {
            lastUnknown = i
        }
    }
    if (remaining == 0) return true
    var secondLast = -1
    for (i in 0..lastUnknown) {
        if (i == hub || intDomains[vars[i]].isFixed || i in reached) continue
        if (reachesSetDirect(cache, inc, i, reached, overlay)) {
            reached.add(i)
            remaining--
        } else {
            secondLast = i
        }
    }
    if (remaining == 0) return true
    for (i in secondLast downTo 0) {
        if (i == hub || intDomains[vars[i]].isFixed || i in reached) continue
        if (!reachesSetDirect(cache, inc, i, reached, overlay)) return false
        reached.add(i)
    }
    return true
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
private fun PropagationState.forwardReachesAllUnfixed(
    cache: ReginCache,
    inc: ReginIncrementalState,
    hub: Int,
    unfixedCount: Int,
    reached: GenerationMarks,
    queue: IntArray,
    overlay: FastMatchOverlay?,
): Boolean {
    val vars = inc.vars
    reached.clear()
    reached.add(hub)
    queue[0] = hub
    var head = 0
    var tail = 1
    var bestIdx = -1
    var bestSize = -1L
    while (head < tail && head < REGIN_DETOUR_MAX_PROBES) {
        val u = queue[head++]
        intDomains[vars[u]].values.forEachValue { raw ->
            finiteWork.check()
            val vid = cache.findId(u, raw)
            if (vid !in 0 until inc.valueCap) return false
            val holder = overlay?.holderOf(inc, vid) ?: inc.matchVal[vid]
            if (holder >= 0 && !intDomains[vars[holder]].isFixed && reached.add(holder)) {
                val pos = tail++
                queue[pos] = holder
                if (tail == unfixedCount) return true
                if (head == 1) {
                    val size = intDomains[vars[holder]].valueCount
                    if (size > bestSize) {
                        bestSize = size
                        bestIdx = pos
                    }
                }
            }
        }
        if (head == 1 && bestIdx > 1) {
            val swap = queue[1]
            queue[1] = queue[bestIdx]
            queue[bestIdx] = swap
        }
        if (head >= 2 && (unfixedCount - tail) * REGIN_FAST_SCC_DIRECT_PROBE_RATIO <= tail) break
    }
    if (tail == unfixedCount) return true
    if (head == tail) return false
    // Check each remaining unreached variable against unexpanded reached peers in O(1) per probe.
    val n = inc.n
    val probeEnd = minOf(tail, head + REGIN_DETOUR_MAX_PROBES)
    for (u in 0 until n) {
        if (intDomains[vars[u]].isFixed || u in reached) continue
        val mu = overlay?.matchOf(inc, u) ?: inc.matchVar[u]
        var found = false
        for (qIdx in head until probeEnd) {
            finiteWork.check()
            val w = queue[qIdx]
            val src = cache.sourceValueForRowOrNull(w, mu)
            if (src != null && src in intDomains[vars[w]]) {
                reached.add(u)
                queue[tail++] = u
                found = true
                break
            }
        }
        if (!found) return false
    }
    return true
}

private fun PropagationState.buildFastMatchOverlay(
    cache: ReginCache,
    inc: ReginIncrementalState,
    exposed: IntArrayList,
): FastMatchOverlay? {
    val count = exposed.size
    val vars = IntArray(count * 2)
    val newMatch = IntArray(count * 2) { -1 }
    // Place fixed exposed variables first so their forced value cannot be taken by an unfixed peer.
    var w = 0
    for (k in 0 until count) {
        val u = exposed[k]
        if (intDomains[inc.vars[u]].isFixed) vars[w++] = u
    }
    for (k in 0 until count) {
        val u = exposed[k]
        if (!intDomains[inc.vars[u]].isFixed) vars[w++] = u
    }
    val overlay = FastMatchOverlay(vars, newMatch, count)
    for (k in 0 until count) {
        if (!assignFastExposedMatch(cache, inc, overlay, k, count)) return null
    }
    return overlay
}

@Suppress("ReturnCount")
private fun PropagationState.assignFastExposedMatch(
    cache: ReginCache,
    inc: ReginIncrementalState,
    overlay: FastMatchOverlay,
    k: Int,
    exposedCount: Int,
): Boolean {
    val u = overlay.vars[k]
    val domU = intDomains[inc.vars[u]]
    // Check values freed by exposed variables directly in O(exposedCount) regardless of domain width.
    for (j in 0 until exposedCount) {
        checkFiniteWork()
        val fv = inc.matchVar[overlay.vars[j]]
        if (overlay.isClaimed(fv)) continue
        val src = cache.sourceValueForRowOrNull(u, fv)
        if (src != null && src in domU) {
            overlay.newMatch[k] = fv
            return true
        }
    }
    if (inc.valueCap > inc.n && pickFastFreeValue(cache, inc, overlay, k, u, domU)) return true
    var probes = 0
    domU.values.forEachValue { raw ->
        checkFiniteWork()
        val vid = cache.findId(u, raw)
        if (vid in 0 until inc.valueCap && !overlay.isClaimed(vid)) {
            val holder = overlay.holderOf(inc, vid)
            if (holder >= 0 && !overlay.isReassigned(holder) && !intDomains[inc.vars[holder]].isFixed &&
                tryRelayToFreedValue(cache, inc, overlay, k, exposedCount, vid, holder)
            ) {
                return true
            }
        }
        if (++probes >= REGIN_DETOUR_MAX_PROBES) return false
    }
    return false
}

@Suppress("LongParameterList")
private fun PropagationState.pickFastFreeValue(
    cache: ReginCache,
    inc: ReginIncrementalState,
    overlay: FastMatchOverlay,
    k: Int,
    u: Int,
    domU: IntDomain,
): Boolean {
    var probes = 0
    domU.values.forEachValue { raw ->
        checkFiniteWork()
        val vid = cache.findId(u, raw)
        if (vid in 0 until inc.valueCap && !overlay.isClaimed(vid) && overlay.holderOf(inc, vid) < 0) {
            overlay.newMatch[k] = vid
            return true
        }
        if (++probes >= REGIN_DETOUR_MAX_PROBES) return false
    }
    return false
}

// Completes a 2-hop augmenting path `u -> vid -> holder -> fv` directly against live domains.
@Suppress("LongParameterList")
private fun PropagationState.tryRelayToFreedValue(
    cache: ReginCache,
    inc: ReginIncrementalState,
    overlay: FastMatchOverlay,
    k: Int,
    exposedCount: Int,
    vid: Int,
    holder: Int,
): Boolean {
    val domHolder = intDomains[inc.vars[holder]]
    for (j in 0 until exposedCount) {
        checkFiniteWork()
        val fv = inc.matchVar[overlay.vars[j]]
        if (overlay.isClaimed(fv)) continue
        val src = cache.sourceValueForRowOrNull(holder, fv)
        if (src != null && src in domHolder) {
            overlay.newMatch[k] = vid
            val slot = overlay.size++
            overlay.vars[slot] = holder
            overlay.newMatch[slot] = fv
            return true
        }
    }
    return false
}

private fun PropagationState.reachesFreeDirect(
    cache: ReginCache,
    inc: ReginIncrementalState,
    i: Int,
    reached: GenerationMarks,
    overlay: FastMatchOverlay?,
): Boolean {
    intDomains[inc.vars[i]].values.forEachValue { raw ->
        checkFiniteWork()
        val vid = cache.findId(i, raw)
        if (vid in 0 until inc.valueCap) {
            val holder = overlay?.holderOf(inc, vid) ?: inc.matchVal[vid]
            if (holder < 0 || holder in reached) return true
        }
    }
    return false
}

private fun PropagationState.reachesSetDirect(
    cache: ReginCache,
    inc: ReginIncrementalState,
    i: Int,
    reached: GenerationMarks,
    overlay: FastMatchOverlay?,
): Boolean {
    intDomains[inc.vars[i]].values.forEachValue { raw ->
        finiteWork.check()
        val vid = cache.findId(i, raw)
        if (vid in 0 until inc.valueCap) {
            val holder = overlay?.holderOf(inc, vid) ?: inc.matchVal[vid]
            if (holder >= 0 && holder in reached) return true
        }
    }
    return false
}

// Patches SCC components touched by deleted edges, repairing broken matched edges along shortest
// augmenting paths when possible and rebuilding only when a domain widened or state is uninitialized.
@Suppress("CyclomaticComplexMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
private fun reginDelta(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
    fixedExcluded: Boolean,
): IntArray? {
    val vars = inc.vars
    val n = inc.n
    val scratch = state.dirtyScratch(inc.total)
    // Only deleting an intra-component edge can split an SCC; cross-component edges carry no cycle.
    val dirtyLabels = scratch?.dirtyLabels?.also { it.clear() } ?: IntHashSet()
    val exposedVars = scratch?.exposedVars?.also { it.clear() } ?: IntArrayList()
    val trackDirty = inc.labelsValid.value != 0
    var preserved = inc.aliased
    for (i in 0 until n) {
        val prev = inc.domRef[i].value
            ?: return reginRebuild(state, cache, inc, valuesPerVar, premises, mirror, fixedExcluded)
        val cur = state.intDomains[vars[i]]
        if (cur === prev) continue
        val matchedId = inc.matchVar[i]
        if (matchedId < 0) return reginRebuild(state, cache, inc, valuesPerVar, premises, mirror, fixedExcluded)
        if (!trackDirty && !preserved) {
            val matchedSource = cache.sourceValueForRowOrNull(i, matchedId)
            val prevMask = prev.singleWordMaskAt(prev.min)
            val curMask = if (prevMask != 0L) cur.singleWordMaskAt(prev.min) else 0L
            if (curMask != 0L && matchedSource != null) {
                if ((curMask and prevMask.inv()) != 0L) {
                    return reginRebuild(state, cache, inc, valuesPerVar, premises, mirror, fixedExcluded)
                }
                if (matchedSource !in cur) exposedVars.add(i)
                continue
            }
        }
        val monotone = prev.forEachRemovedValue(cur) { v ->
            val vid = cache.idFor(i, v)
            if (preserved) {
                preserved = vid != matchedId && hasDetour(inc, valuesPerVar, i, vid)
            }
            if (vid == matchedId) exposedVars.add(i)
            if (trackDirty && inc.sccId[i] == inc.sccId[n + vid]) {
                dirtyLabels.add(inc.sccId[i])
            }
            true
        }
        // A non-monotone diff means at least one edge was added.
        if (!monotone) return reginRebuild(state, cache, inc, valuesPerVar, premises, mirror, fixedExcluded)
    }
    if (preserved) return null
    var crossScc = false
    if (exposedVars.size > 0) {
        val repair = repairBrokenMatches(inc, valuesPerVar, exposedVars, dirtyLabels, scratch)
        if (repair.hallConflict != null) return repair.hallConflict
        crossScc = repair.crossScc
    }
    val effectiveDirty = if (crossScc || !trackDirty) null else dirtyLabels
    return reginSccReachPrune(state, cache, inc, valuesPerVar, effectiveDirty, premises, mirror, fixedExcluded)
}

// An unmatched i -> v deletion preserves all reachability if i -> w -> j -> v survives.
private fun hasDetour(inc: ReginIncrementalState, rows: Array<IntArray>, i: Int, v: Int): Boolean {
    var probes = 0
    for (w in rows[i]) {
        val j = inc.matchVal[w]
        if (j < 0 && inc.matchVal[v] < 0) return true
        if (j >= 0 && j != i && v in rows[j]) return true
        if (++probes >= REGIN_DETOUR_MAX_PROBES) return false
    }
    return false
}

private class MatchingRepairOutcome(val hallConflict: IntArray?, val crossScc: Boolean)

private val REPAIR_LOCAL = MatchingRepairOutcome(null, false)
private val REPAIR_CROSS = MatchingRepairOutcome(null, true)

private fun repairBrokenMatches(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    exposedVars: IntArrayList,
    dirtyLabels: IntHashSet,
    scratch: ReginDirtyScratch?,
): MatchingRepairOutcome = if (exposedVars.size == 1) {
    repairSingleBrokenMatch(inc, valuesPerVar, exposedVars[0], dirtyLabels, scratch)
} else {
    repairMultipleBrokenMatches(inc, valuesPerVar, exposedVars, dirtyLabels, scratch)
}

// Repairs a single exposed variable with a shortest augmenting path directly against `inc`,
// preferring a path inside its prior SCC so unrelated components keep their labels.
private fun repairSingleBrokenMatch(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    u0: Int,
    dirtyLabels: IntHashSet,
    scratch: ReginDirtyScratch?,
): MatchingRepairOutcome {
    val n = inc.n
    val cap = inc.valueCap
    val oldVid = inc.matchVar[u0]
    val queue = scratch?.bfsQueue ?: IntArray(n)
    val parent = scratch?.parentVar ?: IntArray(n)
    val visited = scratch?.visited ?: GenerationMarks(cap)
    val found = augment(inc, valuesPerVar, u0, queue, parent, visited) { vid ->
        if (vid == oldVid) -1 else inc.matchVal[vid]
    }
    if (found < 0) return unmatched(inc, queue, found)
    var cur = (found ushr 32).toInt()
    var chosen = found.toInt()

    var crossScc = false
    if (chosen != oldVid) inc.matchVal[oldVid] = -1
    while (cur != -1) {
        val prevMatch = inc.matchVar[cur]
        if (crossesScc(inc, cur, chosen, dirtyLabels)) crossScc = true
        if (cur != u0 && crossesScc(inc, cur, prevMatch, dirtyLabels)) crossScc = true
        inc.matchVar[cur] = chosen
        inc.matchVal[chosen] = cur
        chosen = prevMatch
        cur = parent[cur]
    }
    return if (crossScc) REPAIR_CROSS else REPAIR_LOCAL
}

// Whether the reversed edge between variable `i` and value `vid` left its SCC; otherwise that SCC is marked dirty.
private fun crossesScc(inc: ReginIncrementalState, i: Int, vid: Int, dirtyLabels: IntHashSet): Boolean {
    if (inc.sccId[i] != inc.sccId[inc.n + vid]) return true
    dirtyLabels.add(inc.sccId[i])
    return false
}

// The Hall violator an exhausted search left in `queue`.
private fun unmatched(inc: ReginIncrementalState, queue: IntArray, found: Long): MatchingRepairOutcome =
    MatchingRepairOutcome(IntArray((-found - 1L).toInt()) { inc.hallVars[queue[it]] }, false)

// Searches from `u0`, first inside its SCC when its old value shares it. Returns packed `(endVar shl 32) | endVal`
// when an augmenting path reaches a free value, or `-(tail + 1)` when exhausted so `queue[0 until tail]` holds the
// Hall violator variables.
@Suppress("LongParameterList")
private inline fun augment(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    u0: Int,
    queue: IntArray,
    parent: IntArray,
    visited: GenerationMarks,
    holderOf: (vid: Int) -> Int,
): Long {
    val n = inc.n
    val label = inc.sccId[u0]
    var restrictScc = if (inc.labelsValid.value != 0 && label == inc.sccId[n + inc.matchVar[u0]]) label else -1
    while (true) {
        visited.clear()
        var head = 0
        var tail = 1
        queue[0] = u0
        parent[u0] = -1
        while (head < tail) {
            val u = queue[head++]
            for (vid in valuesPerVar[u]) {
                if (restrictScc >= 0 && inc.sccId[n + vid] != restrictScc) continue
                if (!visited.add(vid)) continue
                val holder = holderOf(vid)
                if (holder == -1) return (u.toLong() shl 32) or (vid.toLong() and 0xFFFFFFFFL)
                if (restrictScc >= 0 && inc.sccId[holder] != restrictScc) continue
                parent[holder] = u
                queue[tail++] = holder
            }
        }
        if (restrictScc < 0) return -(tail.toLong() + 1L)
        restrictScc = -1
    }
}

private fun repairMultipleBrokenMatches(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    exposedVars: IntArrayList,
    dirtyLabels: IntHashSet,
    scratch: ReginDirtyScratch?,
): MatchingRepairOutcome {
    val n = inc.n
    val cap = inc.valueCap
    // Repair finishes before SCC labeling, which overwrites both prefixes before reading them.
    val workMatchVar = scratch?.compact ?: IntArray(n)
    val workMatchVal = scratch?.canonical ?: IntArray(cap)
    inc.matchVar.copyInto(workMatchVar)
    inc.matchVal.copyInto(workMatchVal)
    val broken = BooleanArray(n)
    for (k in 0 until exposedVars.size) {
        val u = exposedVars[k]
        broken[u] = true
        val oldVid = workMatchVar[u]
        if (oldVid >= 0) workMatchVal[oldVid] = -1
        workMatchVar[u] = -1
    }
    val queue = scratch?.bfsQueue ?: IntArray(n)
    val parent = scratch?.parentVar ?: IntArray(n)
    val visited = scratch?.visited ?: GenerationMarks(cap)
    for (k in 0 until exposedVars.size) {
        val u0 = exposedVars[k]
        val found = augment(inc, valuesPerVar, u0, queue, parent, visited) { workMatchVal[it] }
        if (found < 0) return unmatched(inc, queue, found)
        var cur = (found ushr 32).toInt()
        var chosen = found.toInt()
        while (cur != -1) {
            val prevMatch = workMatchVar[cur]
            workMatchVar[cur] = chosen
            workMatchVal[chosen] = cur
            chosen = prevMatch
            cur = parent[cur]
        }
    }
    return commitRepairedMatching(inc, workMatchVar, workMatchVal, broken, dirtyLabels)
}

// Commits only changed slots to the reversible arrays and checks whether any reversed edge crossed old SCCs.
private fun commitRepairedMatching(
    inc: ReginIncrementalState,
    workMatchVar: IntArray,
    workMatchVal: IntArray,
    broken: BooleanArray,
    dirtyLabels: IntHashSet,
): MatchingRepairOutcome {
    val n = inc.n
    var crossScc = false
    for (i in 0 until n) {
        val oldVid = inc.matchVar[i]
        val newVid = workMatchVar[i]
        if (oldVid == newVid) continue
        if (crossesScc(inc, i, newVid, dirtyLabels)) crossScc = true
        if (!broken[i] && crossesScc(inc, i, oldVid, dirtyLabels)) crossScc = true
        if (workMatchVal[oldVid] == -1) inc.matchVal[oldVid] = -1
    }
    for (i in 0 until n) {
        val newVid = workMatchVar[i]
        if (inc.matchVar[i] == newVid) continue
        inc.matchVar[i] = newVid
        inc.matchVal[newVid] = i
    }
    return if (crossScc) REPAIR_CROSS else REPAIR_LOCAL
}

// A matched value can be freed along any alternating path to a free value.
// If every non-singleton has such a path and singletons are isolated, every
// remaining choice has support. A miss in either sweep leaves the proof to SCCs.
private fun allReachFree(
    inc: ReginIncrementalState,
    rows: Array<IntArray>,
    state: PropagationState,
    fixedExcluded: Boolean,
): Boolean {
    val reached = state.dirtyScratch(inc.total)?.visited ?: GenerationMarks(inc.n)
    reached.clear()
    var lastUnknown = -1
    for (i in rows.indices) {
        if (rows[i].size == 1) continue
        var live = false
        for (v in rows[i]) {
            val holder = inc.matchVal[v]
            if (holder < 0 || holder in reached) {
                live = true
                if (fixedExcluded) break
            } else if (rows[holder].size == 1) {
                return false
            }
        }
        if (live) reached.add(i) else lastUnknown = i
    }
    for (i in lastUnknown downTo 0) {
        if (rows[i].size == 1 || i in reached) continue
        if (rows[i].none { v -> inc.matchVal[v] < 0 || inc.matchVal[v] in reached }) return false
        reached.add(i)
    }
    return true
}

// Orients the graph (matched value→var, unmatched var→value) and prunes unmatched edges with no support.
// Null dirtyLabels relabels every SCC; otherwise only the dirty components are re-decomposed, since a
// deletion can only split its own component. Canonical min-node labels make both paths agree.
@Suppress("LongParameterList")
private fun reginSccReachPrune(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    dirtyLabels: IntHashSet?,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
    fixedExcluded: Boolean,
): IntArray? {
    val total = inc.total
    val hasFreeValue = inc.valueCap > inc.n
    if (hasFreeValue && allReachFree(inc, valuesPerVar, state, fixedExcluded)) {
        inc.labelsValid.set(0)
        return null
    }
    // With no free values and dirtyLabels != null, every surviving edge stayed intra-SCC prior to this fire,
    // so only components in dirtyLabels can split or lose support; build and prune directly over the dirty subgraph.
    try {
        if (!hasFreeValue && dirtyLabels != null) {
            if (dirtyLabels.isEmpty()) return null
            val dirty = recomputeDirtySccFromRows(state, inc, valuesPerVar, dirtyLabels)
            return pruneUnsupportedEdges(
                state, cache, inc, valuesPerVar, dirty.nodes, null,
                dirty.rawRank, dirty.sccCount, null, premises, mirror,
            )
        }
        val adj: Array<IntArrayList>
        val reached: ReginReachability?
        if (hasFreeValue) {
            val (forward, reverse) = cache.graph(state, total).buffers(total)
            orientMatchedGraph(state, inc, valuesPerVar, forward, reverse)
            adj = forward
            val queue = state.dirtyScratch(total)?.bfsQueue ?: IntArray(total)
            reached = ReginReachability(inc.n, total, queue).also { r ->
                r.markFreePaths(reverse, state) { inc.matchVal[it] == -1 }
            }
        } else {
            adj = cache.graph(state, total).forwardBuffers(total)
            orientForwardMatchedGraph(state, inc, valuesPerVar, adj)
            reached = null
        }
        // An empty dirtyLabels means no intra-component deletion, so every label is still valid.
        var rawRank: IntArray? = null
        var sccCount = 0
        if (dirtyLabels == null) {
            val tarjan = relabelAllScc(state, adj, inc)
            rawRank = tarjan.sccId
            sccCount = tarjan.count
            inc.labelsValid.set(1)
        } else if (!dirtyLabels.isEmpty()) {
            recomputeDirtySccFromRows(state, inc, valuesPerVar, dirtyLabels)
        }
        return pruneUnsupportedEdges(
            state, cache, inc, valuesPerVar, null, adj, rawRank, sccCount, reached, premises, mirror,
        )
    } catch (interrupted: FinitePropagationInterrupted) {
        inc.labelsValid.set(0)
        throw interrupted
    }
}

private class DirtySccResult(val nodes: IntArrayList, val rawRank: IntArray?, val sccCount: Int)

// Keeps only edges between endpoints with the same previous label, so distinct dirty components never merge.
private fun recomputeDirtySccFromRows(
    state: PropagationState,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    dirtyLabels: IntHashSet,
): DirtySccResult {
    val n = inc.n
    val total = inc.total
    val scratch = state.dirtyScratch(total)
    // Only nodes in a dirty component are read through compact, and every such slot is overwritten.
    val compact = scratch?.compact ?: IntArray(total)
    val dirtyNodes = scratch?.nodes ?: IntArrayList()
    collectDirtyNodes(inc, dirtyLabels, compact, dirtyNodes)
    val d = dirtyNodes.size
    if (d == 0) return DirtySccResult(dirtyNodes, null, 0)
    val sub = scratch?.sub ?: Array(d) { IntArrayList() }
    for (c in 0 until d) {
        sub[c].clear()
        val u = dirtyNodes[c]
        val uScc = inc.sccId[u]
        if (u < n) {
            val matched = inc.matchVar[u]
            for (vid in valuesPerVar[u]) {
                if (vid == matched) continue
                val vNode = n + vid
                if (inc.sccId[vNode] == uScc) sub[c].add(compact[vNode])
            }
        } else {
            val holder = inc.matchVal[u - n]
            if (holder >= 0 && inc.sccId[holder] == uScc) sub[c].add(compact[holder])
        }
    }
    val tarjan = relabelDirtyNodes(state, inc, sub, dirtyNodes, scratch)
    return DirtySccResult(dirtyNodes, tarjan.sccId, tarjan.count)
}

// Lists the nodes of the dirty components, with each one's position in `compact`.
private fun collectDirtyNodes(
    inc: ReginIncrementalState,
    dirtyLabels: IntHashSet,
    compact: IntArray,
    dirtyNodes: IntArrayList,
) {
    dirtyNodes.clear()
    for (node in 0 until inc.total) {
        if (dirtyLabels.contains(inc.sccId[node])) {
            compact[node] = dirtyNodes.size
            dirtyNodes.add(node)
        }
    }
}

// Splits the dirty components by `sub`, the graph over positions in `dirtyNodes`.
private fun relabelDirtyNodes(
    state: PropagationState,
    inc: ReginIncrementalState,
    sub: Array<IntArrayList>,
    dirtyNodes: IntArrayList,
    scratch: ReginDirtyScratch?,
): ReginTarjanScratch {
    val d = dirtyNodes.size
    val tarjan = state.reginTarjanComponents(sub, d)
    val raw = tarjan.sccId
    val canonical = scratch?.canonical ?: IntArray(d)
    canonical.fill(Int.MAX_VALUE, 0, d)
    for (c in 0 until d) {
        val r = raw[c]
        if (dirtyNodes[c] < canonical[r]) canonical[r] = dirtyNodes[c]
    }
    for (c in 0 until d) inc.sccId[dirtyNodes[c]] = canonical[raw[c]]
    return tarjan
}

// The passes are separate methods so each compiles apart: one body holding every loop is recompiled whole for each
// loop it enters on-stack.
private fun orientMatchedGraph(
    state: PropagationState,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    adj: Array<IntArrayList>,
    radj: Array<IntArrayList>,
) = forEachMatchedArc(inc.n, valuesPerVar, { inc.matchVar[it] }) { from, to ->
    state.finiteWork.check()
    adj[from].add(to)
    radj[to].add(from)
}

private fun orientForwardMatchedGraph(
    state: PropagationState,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    adj: Array<IntArrayList>,
) = forEachMatchedArc(inc.n, valuesPerVar, { inc.matchVar[it] }) { from, to ->
    state.finiteWork.check()
    adj[from].add(to)
}

// Canonical min-node labels are written reversibly, a no-op for unchanged components.
private fun relabelAllScc(
    state: PropagationState,
    adj: Array<IntArrayList>,
    inc: ReginIncrementalState,
): ReginTarjanScratch {
    val total = inc.total
    val tarjan = state.reginTarjanComponents(adj, total)
    val raw = tarjan.sccId
    val canon = state.dirtyScratch(total)?.canonical ?: IntArray(total)
    canon.fill(Int.MAX_VALUE, 0, total)
    for (node in 0 until total) if (node < canon[raw[node]]) canon[raw[node]] = node
    for (node in 0 until total) inc.sccId[node] = canon[raw[node]]
    return tarjan
}

private fun hasUnsupportedEdge(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    dirtyNodes: IntArrayList?,
    reached: ReginReachability?,
): Boolean {
    val n = inc.n
    for (c in 0 until (dirtyNodes?.size ?: n)) {
        val i = if (dirtyNodes == null) c else dirtyNodes[c]
        if (i >= n) continue
        val matched = inc.matchVar[i]
        val iScc = inc.sccId[i]
        for (vid in valuesPerVar[i]) {
            if (vid == matched) continue
            val vNode = n + vid
            if (iScc == inc.sccId[vNode]) continue
            if (reached != null && reached[vNode]) continue
            return true
        }
    }
    return false
}

// Prune unsupported unmatched edges of `dirtyNodes`, or of every variable when null: different SCC and not reachable
// from a free value. Components are ordered bottom-up so each Hall set stays local to its target SCC.
@Suppress("LongParameterList")
private fun pruneUnsupportedEdges(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    dirtyNodes: IntArrayList?,
    adj: Array<IntArrayList>?,
    rawRank: IntArray?,
    sccCount: Int,
    reached: ReginReachability?,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
): IntArray? {
    if (!hasUnsupportedEdge(inc, valuesPerVar, dirtyNodes, reached)) return null
    val effectiveRank: IntArray
    val effectiveCount: Int
    if (rawRank != null) {
        effectiveRank = rawRank
        effectiveCount = sccCount
    } else {
        val tarjan = state.reginTarjanComponents(checkNotNull(adj), inc.total)
        effectiveRank = tarjan.sccId
        effectiveCount = tarjan.count
    }
    val cuts = ReginHallCuts.build(
        state, cache, inc, valuesPerVar, dirtyNodes, effectiveRank, effectiveCount, reached, premises,
    )
    val prevLabelsValid = inc.labelsValid.value
    return try {
        cuts.advance(state, mirror)
    } catch (interrupted: FinitePropagationInterrupted) {
        cache.pauseCuts(state, cuts, prevLabelsValid)
        throw interrupted
    }
}

internal class ReginDirtyScratch(val capacity: Int) {
    val compact = IntArray(capacity)
    val nodes = IntArrayList()
    val sub = Array(capacity) { IntArrayList() }
    val canonical = IntArray(capacity)
    val bfsQueue = IntArray(capacity)
    val parentVar = IntArray(capacity)
    val visited = GenerationMarks(capacity)
    val dirtyLabels = IntHashSet()
    val exposedVars = IntArrayList()
    val wordMasks = LongArray(minOf(capacity, Long.SIZE_BITS))
}

private fun PropagationState.dirtyScratch(total: Int): ReginDirtyScratch? {
    if (total > REGIN_RETAINED_DIRTY_NODES) return null
    val current = reginDirtyScratch
    if (current != null && current.capacity >= total) return current
    val capacity = maxOf(total, (current?.capacity ?: 0) * 2).coerceAtMost(REGIN_RETAINED_DIRTY_NODES)
    return ReginDirtyScratch(capacity).also { reginDirtyScratch = it }
}
