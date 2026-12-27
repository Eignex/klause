package com.eignex.klause.factor.bool

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PbAccumulator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.boolPinnedAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.moveBoolWatcher
import com.eignex.util.collections.IntArrayList

internal class CardinalityPropagator(
    val boolVars: IntArray,
    val intVars: IntArray,
    val literals: IntArray,
    private val min: Int,
    private val max: Int,
) : Propagator {

    // -1 when `min + 1` exceeds the literal count, which the watched scheme can't represent.
    private val atLeastWatchSize: Int =
        if (min == 0) 0 else (min + 1).let { if (it > literals.size) -1 else it }

    private val atMostWatchSize: Int =
        if (max == literals.size) {
            0
        } else {
            (literals.size - max + 1).let {
                if (it > literals.size) -1 else it
            }
        }

    // Generalizes the two-watch scheme to cardinality (Chai and Kuehlmann, "A fast pseudo-Boolean
    // constraint solver", IEEE TCAD 24(3), 2005, https://doi.org/10.1109/TCAD.2004.842808):
    //  - At-least side: watch `min + 1` literals. When one becomes false with no non-false replacement,
    //    the remaining `min` must all be true.
    //  - At-most side: watch `n - max + 1` literals as non-true. When one becomes true with no non-true
    //    replacement, the remaining `n - max` must all be false.
    // Session-level propagation runs through `BasePbRows`; this watched path serves isolated calls and fallback.
    override val initialBoolWatchers: IntArray? = run {
        if (atLeastWatchSize < 0 || atMostWatchSize < 0) return@run null
        if (atLeastWatchSize == 0 && atMostWatchSize == 0) return@run null
        val out = IntArray(atLeastWatchSize + atMostWatchSize)
        var w = 0
        for (i in 0 until atLeastWatchSize) out[w++] = literals[i]
        for (i in 0 until atMostWatchSize) out[w++] = Lit.negate(literals[i])
        out
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean = if (initialBoolWatchers != null) {
        propagateWatched(state, factorId)
    } else {
        propagateScanning(state)
    }

    // A min-side failure is explained by the false literals, a max-side failure by the negated true ones.
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        state.basePbRows?.conflictClause(factorId)?.let { return it }
        var trueCount = 0
        var falseCount = 0
        for (lit in literals) {
            val v = Lit.variable(lit)
            if (!state.boolAssignedAt(v)) continue
            if (Lit.evaluate(lit, state.boolValueAt(v))) trueCount++ else falseCount++
        }
        return when {
            literals.size - falseCount < min -> antecedents(state, excludeVar = -1, collectTrue = false, falseCount)
            trueCount > max -> antecedents(state, excludeVar = -1, collectTrue = true, trueCount)
            else -> null
        }
    }

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        if (payload.size == 4) return checkNotNull(state.basePbRows).explain(payload, atTrail, atLevel)
        return explainOwnPin(state, excludeVar = payload[0], collectTrue = payload[1] != 0, atTrail = atTrail)
    }

    // Loads the relevant half as a `≥` reason for cutting-planes analysis: a forced-true own literal selects
    // `Σ ℓ ≥ min`, a forced-false one `Σ ¬ℓ ≥ n − max`. A seed (`forcedLit == Lit.NONE`) picks the violated side.
    fun loadReason(acc: PbAccumulator, forcedLit: Int, state: PropagationState): Boolean {
        val n = literals.size
        val ones = LongArray(n) { 1L }
        fun loadAtLeast() = if (min <= 0) false else acc.loadPb(ones, literals, geBound = min.toLong())
        fun loadAtMost(): Boolean {
            if (max >= n) return false
            val flipped = IntArray(n) { literals[it] xor 1 }
            return acc.loadPb(ones, flipped, geBound = (n - max).toLong())
        }
        if (forcedLit == Lit.NONE) {
            // Seed: pick the violated bound from the current assignment.
            var trueCount = 0
            var nonFalse = 0
            for (lit in literals) {
                val v = Lit.variable(lit)
                if (!state.boolAssignedAt(v)) {
                    nonFalse++
                } else if (Lit.evaluate(lit, state.boolValueAt(v))) {
                    trueCount++
                    nonFalse++
                }
            }
            return when {
                trueCount > max -> loadAtMost()
                nonFalse < min -> loadAtLeast()
                else -> false
            }
        }
        val v = Lit.variable(forcedLit)
        var coefficient = 0
        for (lit in literals) {
            if (Lit.variable(lit) == v) {
                coefficient += if (Lit.isPositive(lit)) 1 else -1
            }
        }
        if (coefficient == 0) return false
        return if ((coefficient > 0) == Lit.isPositive(forcedLit)) loadAtLeast() else loadAtMost()
    }

    private fun reasonForPin(state: PropagationState, excludeVar: Int, collectTrue: Boolean): IntArray? = when {
        state.currentLevel == 0 -> null
        state.undoLogging -> state.lazyReason(intArrayOf(excludeVar, if (collectTrue) 1 else 0))
        else -> antecedentsForPin(state, excludeVar, collectTrue)
    }

    private fun explainOwnPin(state: PropagationState, excludeVar: Int, collectTrue: Boolean, atTrail: Int): IntArray {
        val reasons = state.booleanReasons
        val out = IntArrayList()
        for (lit in literals) {
            val v = Lit.variable(lit)
            if (v == excludeVar || !state.boolAssignedAt(v)) continue
            if (Lit.evaluate(lit, state.boolValueAt(v)) != collectTrue) continue
            val level = reasons.levelAt(v)
            if (level <= state.bindingTop || (atTrail >= 0 && !state.boolPinnedAt(v, atTrail))) continue
            out.add(if (collectTrue) Lit.negate(lit) else lit)
        }
        return out.toIntArray()
    }

    // At-least pins are explained by the false literals, at-most pins by the negated true literals.
    private fun antecedentsForPin(state: PropagationState, excludeVar: Int, collectTrue: Boolean): IntArray? {
        var n = 0
        for (lit in literals) {
            val v = Lit.variable(lit)
            if (v == excludeVar || !state.boolAssignedAt(v)) continue
            if (Lit.evaluate(lit, state.boolValueAt(v)) == collectTrue) n++
        }
        return if (n == 0) null else antecedents(state, excludeVar, collectTrue, n)
    }

    private fun antecedents(state: PropagationState, excludeVar: Int, collectTrue: Boolean, count: Int): IntArray {
        val out = IntArray(count)
        var w = 0
        for (lit in literals) {
            val v = Lit.variable(lit)
            if (v == excludeVar || !state.boolAssignedAt(v)) continue
            if (Lit.evaluate(lit, state.boolValueAt(v)) == collectTrue) {
                out[w++] = if (collectTrue) Lit.negate(lit) else lit
            }
        }
        return out
    }

    // Each side keeps watched indices in `perm[0 until watchSize]` and outside indices in `perm[watchSize until n]`,
    // with a cyclic scan cursor over the outside suffix for O(1) amortized watch replacement.
    private class SideWatches(n: Int, val watchSize: Int) {
        val perm = IntArray(n) { it }
        var cursor: Int = watchSize
    }

    private class WatchState(val atLeast: SideWatches?, val atMost: SideWatches?)

    private fun propagateWatched(state: PropagationState, factorId: Int): Boolean {
        val ws = (state.refPayload[factorId] as? WatchState) ?: WatchState(
            atLeast = if (atLeastWatchSize > 0) SideWatches(literals.size, atLeastWatchSize) else null,
            atMost = if (atMostWatchSize > 0) SideWatches(literals.size, atMostWatchSize) else null,
        ).also { state.refPayload[factorId] = it }
        if (ws.atLeast != null && !propagateSide(state, factorId, ws.atLeast, atLeast = true)) return false
        if (ws.atMost != null && !propagateSide(state, factorId, ws.atMost, atLeast = false)) return false
        return true
    }

    // The two sides mirror under literal negation: a watcher at the bad value (false for at-least, true for
    // at-most) swaps with an outside literal not at that value, or else the other watched literals are pinned.
    private fun propagateSide(
        state: PropagationState,
        factorId: Int,
        side: SideWatches,
        atLeast: Boolean,
    ): Boolean {
        val triggerValue = !atLeast
        val perm = side.perm
        val watchSize = side.watchSize
        val n = perm.size
        val outsideCount = n - watchSize
        for (i in 0 until watchSize) {
            val watchedIdx = perm[i]
            if (!litIs(state, watchedIdx, triggerValue)) continue
            var found = -1
            if (outsideCount > 0) {
                var pos = side.cursor
                var checked = 0
                while (checked < outsideCount) {
                    if (!litIs(state, perm[pos], triggerValue)) {
                        found = pos
                        break
                    }
                    pos++
                    if (pos == n) pos = watchSize
                    checked++
                }
            }
            if (found < 0) return unitPinWatched(state, perm, watchSize, i, pinTrue = atLeast)
            val repIdx = perm[found]
            perm[i] = repIdx
            perm[found] = watchedIdx
            side.cursor = if (found + 1 < n) found + 1 else watchSize
            val from = if (atLeast) literals[watchedIdx] else Lit.negate(literals[watchedIdx])
            val to = if (atLeast) literals[repIdx] else Lit.negate(literals[repIdx])
            state.moveBoolWatcher(factorId, from, to)
        }
        return true
    }

    private fun unitPinWatched(
        state: PropagationState,
        perm: IntArray,
        watchSize: Int,
        skipIdx: Int,
        pinTrue: Boolean,
    ): Boolean {
        for (i in 0 until watchSize) {
            if (i == skipIdx) continue
            val lit = literals[perm[i]]
            val v = Lit.variable(lit)
            if (!state.boolAssignedAt(v)) {
                val ant = reasonForPin(state, v, collectTrue = !pinTrue)
                if (!state.pinBool(v, Lit.isPositive(lit) == pinTrue, ant)) return false
            } else if (Lit.evaluate(lit, state.boolValueAt(v)) != pinTrue) {
                return false
            }
        }
        return true
    }

    private fun litIs(state: PropagationState, idx: Int, value: Boolean): Boolean {
        val lit = literals[idx]
        val v = Lit.variable(lit)
        return state.boolAssignedAt(v) && Lit.evaluate(lit, state.boolValueAt(v)) == value
    }

    // O(n) per fire, for shapes the watched scheme can't represent.
    private fun propagateScanning(state: PropagationState): Boolean {
        var trueCount = 0
        var falseCount = 0
        for (lit in literals) {
            val v = Lit.variable(lit)
            if (!state.boolAssignedAt(v)) continue
            if (Lit.evaluate(lit, state.boolValueAt(v))) trueCount++ else falseCount++
        }
        val unassigned = literals.size - trueCount - falseCount
        if (trueCount > max) return false
        if (trueCount + unassigned < min) return false
        return when {
            unassigned == 0 -> true
            trueCount == max -> pinUnassigned(state, pinTrue = false)
            trueCount + unassigned == min -> pinUnassigned(state, pinTrue = true)
            else -> true
        }
    }

    private fun pinUnassigned(state: PropagationState, pinTrue: Boolean): Boolean {
        val ant = reasonForPin(state, excludeVar = -1, collectTrue = !pinTrue)
        for (lit in literals) {
            val v = Lit.variable(lit)
            if (state.boolAssignedAt(v)) continue
            if (!state.pinBool(v, Lit.isPositive(lit) == pinTrue, ant)) return false
        }
        return true
    }
}
