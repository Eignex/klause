package com.eignex.klause.factor.scheduling.internals

internal class OmegaScratch(n: Int) {
    val est = LongArray(n)
    val energy = LongArray(n)
    val lct = LongArray(n)
}

// The est-suffixes Ω of the edge-finding set Θ. Once `Θ ≺ i`, Ω's energy beyond what fits beside `i` over
// its window, `rest(Ω, c_i) = e_Ω − (C − c_i)(lct_Ω − est_Ω)`, must run before `i` starts, so a positive
// rest gives `est_i ≥ est_Ω + ⌈rest / c_i⌉`. Only a positive rest licenses the bound, so it is taken per Ω
// rather than read off Θ's energy envelope.
internal class EdgeFindingOmegas(
    private val lctOrder: IntArray,
    private val byEstDesc: IntArray,
    private val ests: LongArray,
    private val lcts: LongArray,
    private val energies: LongArray,
    scratch: OmegaScratch = OmegaScratch(ests.size),
) {
    private val est = scratch.est
    private val energy = scratch.energy
    private val lct = scratch.lct
    private var thetaSize = 0
    var windowStart: Long = 0L
        private set
    var windowEnd: Long = 0L
        private set

    // Filtering the stable order of completion ranks keeps equal starts in completion
    // order, exactly as sorting the first k ranks would.
    private fun build(k: Int) {
        var e = 0L
        var l = Long.MIN_VALUE
        var p = 0
        for (index in ests.indices) {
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
    fun earliestStartAfter(k: Int, c: Long, cap: Long): Long? {
        if (thetaSize != k) build(k)
        var best = Long.MIN_VALUE
        var bestStart = 0L
        var bestEnd = 0L
        for (p in 0 until k) {
            val rest = energy[p] - (cap - c) * (lct[p] - est[p])
            if (rest <= 0L) continue
            val bound = est[p] + (rest + c - 1L) / c
            if (bound > best) {
                best = bound
                bestStart = est[p]
                bestEnd = lct[p]
            }
        }
        if (best == Long.MIN_VALUE) return null
        windowStart = bestStart
        windowEnd = bestEnd
        return best
    }
}
