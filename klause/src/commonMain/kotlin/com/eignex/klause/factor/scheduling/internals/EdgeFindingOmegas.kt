package com.eignex.klause.factor.scheduling.internals

import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

internal class OmegaScratch(n: Int) {
    val est = LongArray(n)
    val energy = LongArray(n)
    val lct = LongArray(n)
    val demandSlot = MutableLongIntMap()
    val cachedDemands = LongArrayList()
    val cachedBound = LongArrayList()
    val cachedStart = LongArrayList()
    val cachedEnd = LongArrayList()
}

// The est-suffixes Ω of the edge-finding set Θ. Once `Θ ≺ i`, Ω's energy beyond what fits beside `i` over
// its window, `rest(Ω, c_i) = e_Ω − (C − c_i)(lct_Ω − est_Ω)`, must run before `i` starts, so a positive
// rest gives `est_i ≥ est_Ω + ⌈rest / c_i⌉`. Only a positive rest licenses the bound, so it is taken per Ω
// rather than read off Θ's energy envelope. Results are cached per distinct demand within one `(k, cap)` window.
internal class EdgeFindingOmegas(
    internal val lctOrder: IntArray,
    internal val byEstDesc: IntArray,
    internal val ests: LongArray,
    internal val lcts: LongArray,
    internal val energies: LongArray,
    scratch: OmegaScratch = OmegaScratch(ests.size),
) {
    internal val est = scratch.est
    internal val energy = scratch.energy
    internal val lct = scratch.lct
    private val demandSlot = scratch.demandSlot
    private val cachedDemands = scratch.cachedDemands
    private val cachedBound = scratch.cachedBound
    private val cachedStart = scratch.cachedStart
    private val cachedEnd = scratch.cachedEnd
    internal var thetaSize = 0
    internal var cachedCap = 0L
    private var hasLast = false
    private var lastDemand = 0L
    private var lastBound = NO_BOUND
    private var lastStart = 0L
    private var lastEnd = 0L
    internal var cachedResult = NO_BOUND
    var windowStart: Long = 0L
        internal set
    var windowEnd: Long = 0L
        internal set

    init {
        clearCache()
    }

    internal fun clearCache() {
        hasLast = false
        if (cachedDemands.isNotEmpty()) {
            // Remove only inserted keys so clearing stays proportional to the distinct demands queried.
            for (i in 0 until cachedDemands.size) demandSlot.remove(cachedDemands[i])
            cachedDemands.clear()
            cachedBound.clear()
            cachedStart.clear()
            cachedEnd.clear()
        }
    }

    internal fun lookupCache(c: Long): Boolean {
        if (hasLast && c == lastDemand) {
            cachedResult = lastBound
            if (lastBound != NO_BOUND) {
                windowStart = lastStart
                windowEnd = lastEnd
            }
            return true
        }
        val slot = demandSlot.getOrDefault(c, -1)
        if (slot < 0) return false
        val bound = cachedBound[slot]
        val start = cachedStart[slot]
        val end = cachedEnd[slot]
        lastDemand = c
        lastBound = bound
        lastStart = start
        lastEnd = end
        cachedResult = bound
        if (bound != NO_BOUND) {
            windowStart = start
            windowEnd = end
        }
        return true
    }

    internal fun recordCache(demand: Long, bound: Long, start: Long, end: Long) {
        if (hasLast) {
            if (demandSlot.isEmpty()) putCacheEntry(lastDemand, lastBound, lastStart, lastEnd)
            putCacheEntry(demand, bound, start, end)
        }
        hasLast = true
        lastDemand = demand
        lastBound = bound
        lastStart = start
        lastEnd = end
    }

    private fun putCacheEntry(demand: Long, bound: Long, start: Long, end: Long) {
        val slot = cachedDemands.size
        demandSlot.put(demand, slot)
        cachedDemands.add(demand)
        cachedBound.add(bound)
        cachedStart.add(start)
        cachedEnd.add(end)
    }

    // Filtering the stable order of completion ranks keeps equal starts in completion
    // order, exactly as sorting the first k ranks would.
    internal inline fun build(k: Int, onStep: () -> Unit) {
        var e = 0L
        var l = Long.MIN_VALUE
        var p = 0
        for (index in ests.indices) {
            onStep()
            val rank = byEstDesc[index]
            if (rank >= k) continue
            val t = lctOrder[rank]
            e += energies[t]
            if (lcts[t] > l) l = lcts[t]
            est[p] = ests[t]
            energy[p] = e
            lct[p] = l
            if (++p == k) break
        }
        thetaSize = k
    }

    // Null when no Ω has positive rest; otherwise records that winning Ω's window bounds.
    @Suppress("ReturnCount")
    inline fun earliestStartAfter(k: Int, c: Long, cap: Long, onStep: () -> Unit = {}): Long? {
        if (k <= 0) return null
        if (thetaSize != k) {
            thetaSize = 0
            clearCache()
            build(k, onStep)
            cachedCap = cap
        } else if (cachedCap != cap) {
            clearCache()
            cachedCap = cap
        } else if (lookupCache(c)) {
            return if (cachedResult == NO_BOUND) null else cachedResult
        }
        var best = NO_BOUND
        var bestStart = 0L
        var bestEnd = 0L
        for (p in 0 until k) {
            onStep()
            val rest = energy[p] - (cap - c) * (lct[p] - est[p])
            if (rest <= 0L) continue
            val bound = est[p] + (rest + c - 1L) / c
            if (bound > best) {
                best = bound
                bestStart = est[p]
                bestEnd = lct[p]
            }
        }
        recordCache(c, best, bestStart, bestEnd)
        if (best == NO_BOUND) return null
        windowStart = bestStart
        windowEnd = bestEnd
        return best
    }

    internal companion object {
        const val NO_BOUND: Long = Long.MIN_VALUE
    }
}
