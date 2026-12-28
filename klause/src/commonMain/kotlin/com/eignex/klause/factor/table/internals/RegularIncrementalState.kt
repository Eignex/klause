package com.eignex.klause.factor.table.internals

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevLongArray
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.lazyReason
import com.eignex.util.collections.LongArrayList

// Reversible, delta-driven GAC for Regular. A symbol at position i survives iff a forward-reachable state at i
// transitions on it to a backward-reachable state at i+1. Layer bitsets are trailed, and each sweep stops at the
// first unchanged layer past the dirty range.
//
// Pesant, "A Regular Language Membership Constraint for Finite Sequences of Variables", CP 2004,
// https://doi.org/10.1007/978-3-540-30201-8_36.
internal class RegularIncrementalState(
    state: PropagationState,
    private val seq: IntArray,
    private val numStates: Int,
    private val alphabetSize: Int,
    private val transitions: LongArray,
    private val q0: Int,
    private val accepting: IntArray,
) {
    private val owner = state
    private val n = seq.size
    private val w = (numStates + 63) ushr 6

    // n+1 layers of w words each.
    private val fwd = RevLongArray(state, (n + 1) * w)
    private val bwd = RevLongArray(state, (n + 1) * w)
    private val valid = RevInt(state, 0)

    // Read by conflictReason just before the engine backtracks, so it need not be reversible.
    var conflictPrefix: IntArray? = null
        private set

    fun invalidate() {
        valid.set(0)
        conflictPrefix = null
    }

    private fun delta(stateQ: Int, symbol: Long): Int {
        if (stateQ < 1 || stateQ > numStates) return 0
        if (symbol < 1 || symbol > alphabetSize) return 0
        return transitions[(stateQ - 1) * alphabetSize + (symbol - 1).toInt()].toInt()
    }

    private fun testBit(rev: RevLongArray, layer: Int, bit: Int): Boolean =
        (rev[layer * w + (bit ushr 6)] and (1L shl (bit and 63))) != 0L

    private inline fun forEachState(rev: RevLongArray, layer: Int, action: (Int) -> Unit) {
        val base = layer * w
        for (k in 0 until w) {
            owner.checkFiniteWork()
            var word = rev[base + k]
            while (word != 0L) {
                owner.checkFiniteWork()
                val q = (k shl 6) + word.countTrailingZeroBits() + 1
                if (q <= numStates) action(q)
                word = word and (word - 1)
            }
        }
    }

    private fun layerEmpty(rev: RevLongArray, layer: Int): Boolean {
        val base = layer * w
        for (k in 0 until w) {
            owner.checkFiniteWork()
            if (rev[base + k] != 0L) return false
        }
        return true
    }

    private fun writeLayer(rev: RevLongArray, layer: Int, tmp: LongArray): Boolean {
        val base = layer * w
        var changed = false
        for (k in 0 until w) {
            owner.checkFiniteWork()
            if (rev[base + k] != tmp[k]) {
                rev[base + k] = tmp[k]
                changed = true
            }
        }
        return changed
    }

    // fwd(i+1) = { δ(q,s) : q ∈ fwd(i), s ∈ dom(seq(i)) }
    private fun recomputeForward(state: PropagationState, i: Int, scratch: LongArray): Boolean {
        scratch.fill(0L)
        val d = state.intDomains[seq[i]]
        forEachState(fwd, i) { q ->
            d.values.forEachValue { s ->
                state.checkFiniteWork()
                val nx = delta(q, s)
                if (nx != 0) scratch[(nx - 1) ushr 6] = scratch[(nx - 1) ushr 6] or (1L shl ((nx - 1) and 63))
            }
        }
        return writeLayer(fwd, i + 1, scratch)
    }

    private fun hasBackwardSupport(state: PropagationState, d: IntDomain, i: Int, q: Int): Boolean {
        d.values.forEachValue { s ->
            state.checkFiniteWork()
            val nx = delta(q, s)
            if (nx != 0 && testBit(bwd, i + 1, nx - 1)) return true
        }
        return false
    }

    // bwd(i) = { q ∈ fwd(i) : ∃ s ∈ dom(seq(i)), δ(q,s) ∈ bwd(i+1) }
    private fun recomputeBackward(state: PropagationState, i: Int, scratch: LongArray): Boolean {
        scratch.fill(0L)
        val d = state.intDomains[seq[i]]
        forEachState(fwd, i) { q ->
            if (hasBackwardSupport(state, d, i, q)) {
                scratch[(q - 1) ushr 6] = scratch[(q - 1) ushr 6] or (1L shl ((q - 1) and 63))
            }
        }
        return writeLayer(bwd, i, scratch)
    }

    // bwd(n) = accepting ∩ fwd(n)
    private fun recomputeAcceptLayer(scratch: LongArray): Boolean {
        scratch.fill(0L)
        for (q in accepting) {
            owner.checkFiniteWork()
            if (q in 1..numStates && testBit(fwd, n, q - 1)) {
                scratch[(q - 1) ushr 6] = scratch[(q - 1) ushr 6] or (1L shl ((q - 1) and 63))
            }
        }
        return writeLayer(bwd, n, scratch)
    }

    private fun symbolHasSupport(i: Int, s: Long): Boolean {
        forEachState(fwd, i) { q ->
            val nx = delta(q, s)
            if (nx != 0 && testBit(bwd, i + 1, nx - 1)) return true
        }
        return false
    }

    private fun prune(state: PropagationState, lo: Int, hi: Int): Boolean {
        // Reachability reads every symbol each position still holds. With the undo log a position's reason is
        // the graph cut `RegularExplainer` builds if analysis reads it; without one nothing reads reasons.
        val coarse by lazy(LazyThreadSafetyMode.NONE) { collectHoleAndBoundAntecedents(state, seq) }
        for (i in lo..hi) {
            state.checkFiniteWork()
            val d = state.intDomains[seq[i]]
            var toRemove: LongArrayList? = null
            d.values.forEachValue { s ->
                state.checkFiniteWork()
                if (!symbolHasSupport(i, s)) (toRemove ?: LongArrayList().also { toRemove = it }).add(s)
            }
            toRemove?.let {
                val ant = when {
                    state.currentLevel == 0 -> null
                    state.undoLogging -> state.lazyReason(intArrayOf(i))
                    else -> coarse
                }
                if (!state.excludeIntValues(seq[i], it.toLongArray(), ant)) return false
            }
        }
        return true
    }

    fun propagate(state: PropagationState, factorId: Int): Boolean {
        conflictPrefix = null
        val dirty = state.drainIntEventDirtyVars(factorId)
        if (valid.value == 1 && dirty.isEmpty()) return true
        return if (valid.value == 0) rebuild(state) else delta(state, dirty)
    }

    private fun rebuild(state: PropagationState): Boolean {
        val scratch = LongArray(w)
        for (k in 0 until (n + 1) * w) {
            state.checkFiniteWork()
            fwd[k] = 0L
            bwd[k] = 0L
        }
        scratch.fill(0L)
        scratch[(q0 - 1) ushr 6] = 1L shl ((q0 - 1) and 63)
        writeLayer(fwd, 0, scratch)
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (layerEmpty(fwd, i)) {
                conflictPrefix = seq.copyOfRange(0, i)
                return false
            }
            recomputeForward(state, i, scratch)
        }
        if (layerEmpty(fwd, n)) {
            conflictPrefix = seq.copyOf()
            return false
        }
        recomputeAcceptLayer(scratch)
        if (layerEmpty(bwd, n)) return false
        for (i in n - 1 downTo 0) {
            state.checkFiniteWork()
            recomputeBackward(state, i, scratch)
        }
        if (!testBit(bwd, 0, q0 - 1)) return false
        valid.set(1)
        return prune(state, 0, n - 1)
    }

    private fun delta(state: PropagationState, dirty: IntArray): Boolean {
        // A var may occupy several positions.
        var minD = n
        var maxD = -1
        for (i in seq.indices) {
            state.checkFiniteWork()
            val v = seq[i]
            for (d in dirty) {
                state.checkFiniteWork()
                if (d == v) {
                    if (i < minD) minD = i
                    if (i > maxD) maxD = i
                    break
                }
            }
        }
        if (maxD < 0) return true

        val scratch = LongArray(w)
        var lastFwdChanged = minD
        var i = minD
        while (i < n) {
            state.checkFiniteWork()
            if (layerEmpty(fwd, i)) {
                conflictPrefix = seq.copyOfRange(0, i)
                return false
            }
            val ch = recomputeForward(state, i, scratch)
            if (ch) lastFwdChanged = i + 1
            if (i >= maxD && !ch) break
            i++
        }
        if (layerEmpty(fwd, lastFwdChanged)) {
            conflictPrefix = seq.copyOfRange(0, minOf(lastFwdChanged, n))
            return false
        }

        // Forward changes shrink co-reachability, so the backward sweep starts at the deepest changed layer.
        var bwdStart = maxOf(maxD, lastFwdChanged)
        var firstBwdChanged = bwdStart
        if (bwdStart == n) {
            if (recomputeAcceptLayer(scratch)) firstBwdChanged = n
            bwdStart = n - 1
        }
        var j = bwdStart
        while (j >= 0) {
            state.checkFiniteWork()
            val ch = recomputeBackward(state, j, scratch)
            if (ch) firstBwdChanged = j
            if (j <= minD && !ch) break
            j--
        }
        if (!testBit(bwd, 0, q0 - 1)) return false

        // A superset window is sound: an unchanged position finds nothing to remove.
        val lo = maxOf(0, minOf(minD, firstBwdChanged - 1))
        val hi = minOf(n - 1, maxOf(maxD, lastFwdChanged))
        return prune(state, lo, hi)
    }
}
