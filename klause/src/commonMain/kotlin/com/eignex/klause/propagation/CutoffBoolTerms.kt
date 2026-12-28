package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// The Boolean terms `weights(k)·bool(vars(k))` of an objective cutoff. A term off its minimizing value raises the least
// activity by its magnitude `|weights(k)|`; `byWeight` lists the terms heaviest first.
internal class CutoffBoolTerms private constructor(val vars: IntArray, val weights: LongArray, order: IntArray?) {
    constructor(vars: IntArray, weights: LongArray) : this(vars, weights, null)

    // Magnitudes compare unsigned, so a weight of Long.MIN_VALUE, whose magnitude 2^63 reads negative, sorts heaviest.
    val byWeight: IntArray = order
        ?: argsortBy(vars.size) { a, b -> magnitude(b).toULong().compareTo(magnitude(a).toULong()) }

    val floor: BigInt = weights.fold(BIG_ZERO) { total, w -> if (w < 0L) total + bigIntOf(w) else total }
    val magnitudes: BigInt = weights.fold(BIG_ZERO) { total, w -> total + bigIntOf(w).abs() }
    private val magnitudesFitLong: Boolean = magnitudes.fitsLong()

    // The [count] terms whose `slot(k)` is not -1, each at index `slot(k)`, still heaviest first without a sort.
    fun restrictedTo(slot: IntArray, count: Int): CutoffBoolTerms {
        val keptVars = IntArray(count)
        val keptWeights = LongArray(count)
        for (k in vars.indices) {
            val at = slot[k]
            if (at < 0) continue
            keptVars[at] = vars[k]
            keptWeights[at] = weights[k]
        }
        val order = IntArray(count)
        var next = 0
        for (k in byWeight) if (slot[k] >= 0) order[next++] = slot[k]
        return CutoffBoolTerms(keptVars, keptWeights, order)
    }

    // Unsigned: Long.MIN_VALUE stands for 2^63.
    fun magnitude(k: Int): Long = if (weights[k] < 0L) -weights[k] else weights[k]

    fun minimizingLiteral(k: Int): Int = Lit.make(vars[k], weights[k] < 0L)

    fun off(state: PropagationState, k: Int): Boolean {
        val v = vars[k]
        return state.boolAssignedAt(v) && state.boolValueAt(v) == (weights[k] > 0L)
    }

    // Append the false minimizing literal of every term off its minimizing value at trail position [atTrail] (now
    // when negative), except [excluded] and values set at or below the binding top, and return the weight left out.
    // A deduction whose least activity passed its limit by [excess] + 1 still follows from terms weighing [excess]
    // less, so terms set below [atLevel] are left out, lightest first, while their total stays within [excess]. Every
    // term set at [atLevel] stays: a learned clause resolves those away, while each one left in from a lower level
    // would enter it.
    fun premises(
        state: PropagationState,
        atTrail: Int,
        atLevel: Int,
        excluded: Int,
        excess: Long,
        out: IntArrayList,
    ): Long {
        var remaining = excess
        for (i in byWeight.size - 1 downTo 0) {
            state.work++
            val k = byWeight[i]
            if (k == excluded || !off(state, k)) continue
            val v = vars[k]
            val level = state.booleanReasons.levelAt(v)
            if (level <= state.bindingTop || (atTrail >= 0 && !state.boolPinnedAt(v, atTrail))) continue
            val magnitude = magnitude(k)
            if (level < atLevel && magnitude in 0L..remaining) {
                remaining -= magnitude
                continue
            }
            out.add(minimizingLiteral(k))
        }
        return excess - remaining
    }

    // Loads `Σ weights(k)·vars(k) ≤ bound` into [target], folding variables fixed at or below `state.bindingTop`,
    // weakening post-pin conflict-level literals on a pivot reason, and weakening lower-level falsified terms
    // lightest-first within the conflict or forcing overshoot.
    fun loadPb(
        state: PropagationState,
        bound: BigInt,
        target: PbAccumulator,
        budget: ArithmeticLearningBudget,
        conflictLevel: Int,
        pivotVar: Int = -1,
        pivotPos: Int = -1,
    ): Boolean {
        val limit = bound - floor
        if (limit >= magnitudes) return false
        budget.spend(work = vars.size.toLong() * 2L)
        if (magnitudesFitLong && (limit.abs() + magnitudes).fitsLong()) {
            return loadPbCompact(state, limit.toLongExact(), target, conflictLevel, pivotVar, pivotPos)
        }
        return loadPbWide(state, limit, target, budget, conflictLevel, pivotVar, pivotPos)
    }

    // What a term is to the row loaded for a conflict, or for the reason of a pivot pinned at `pivotPos`. A reason
    // skips what its conflict level falsified from the pivot's pin on.
    private enum class Role { SKIPPED, FOLDED_OFF, PIVOT, OFF, OFF_BELOW, FREE }

    private fun roleOf(state: PropagationState, k: Int, conflictLevel: Int, pivotVar: Int, pivotPos: Int): Role {
        val v = vars[k]
        val off = off(state, k)
        val level = state.booleanReasons.levelAt(v)
        return when {
            state.boolAssignedAt(v) && level <= state.bindingTop -> if (off) Role.FOLDED_OFF else Role.SKIPPED
            v == pivotVar -> Role.PIVOT
            !off -> Role.FREE
            level < conflictLevel -> Role.OFF_BELOW
            pivotVar < 0 || pivotPos <= 0 || level > conflictLevel -> Role.OFF
            else -> if (state.booleanReasons.positionAt(v) >= pivotPos) Role.SKIPPED else Role.OFF
        }
    }

    private fun loadPbCompact(
        state: PropagationState,
        limit: Long,
        target: PbAccumulator,
        conflictLevel: Int,
        pivotVar: Int,
        pivotPos: Int,
    ): Boolean {
        var effectiveLimit = limit
        var penalty = 0L
        var pivotWeight = 0L
        for (k in vars.indices) {
            when (roleOf(state, k, conflictLevel, pivotVar, pivotPos)) {
                Role.FOLDED_OFF -> effectiveLimit -= magnitude(k)
                Role.PIVOT -> pivotWeight += magnitude(k)
                Role.OFF, Role.OFF_BELOW -> penalty += magnitude(k)
                Role.SKIPPED, Role.FREE -> Unit
            }
        }
        val excess = if (pivotVar < 0) {
            if (penalty > effectiveLimit) penalty - effectiveLimit - 1L else 0L
        } else {
            if (pivotWeight == 0L) return false
            val slack = effectiveLimit - penalty
            if (pivotWeight > slack) pivotWeight - slack - 1L else 0L
        }
        target.beginCompactCutoff()
        var remaining = excess
        var keptNegFloor = 0L
        for (i in byWeight.size - 1 downTo 0) {
            val k = byWeight[i]
            val role = roleOf(state, k, conflictLevel, pivotVar, pivotPos)
            if (role == Role.SKIPPED || role == Role.FOLDED_OFF) continue
            val w = weights[k]
            val mag = if (w < 0L) -w else w
            if (role == Role.OFF_BELOW && mag <= remaining) {
                remaining -= mag
                continue
            }
            if (!target.addCompactCutoffTerm(vars[k], -w)) {
                return loadPbWide(state, bigIntOf(limit), target, target.budget, conflictLevel, pivotVar, pivotPos)
            }
            if (w < 0L) keptNegFloor += w
        }
        target.finishCompactCutoff(-(effectiveLimit + keptNegFloor))
        return target.hasSafeActivity()
    }

    private fun loadPbWide(
        state: PropagationState,
        limit: BigInt,
        target: PbAccumulator,
        budget: ArithmeticLearningBudget?,
        conflictLevel: Int,
        pivotVar: Int,
        pivotPos: Int,
    ): Boolean {
        budget?.spend(bytes = vars.size.toLong() * 40L)
        var effectiveLimit = limit
        var penalty = BIG_ZERO
        var pivotWeight = BIG_ZERO
        for (k in vars.indices) {
            when (roleOf(state, k, conflictLevel, pivotVar, pivotPos)) {
                Role.FOLDED_OFF -> effectiveLimit -= bigIntOf(weights[k]).abs()
                Role.PIVOT -> pivotWeight += bigIntOf(weights[k]).abs()
                Role.OFF, Role.OFF_BELOW -> penalty += bigIntOf(weights[k]).abs()
                Role.SKIPPED, Role.FREE -> Unit
            }
        }
        val excess = if (pivotVar < 0) {
            if (penalty > effectiveLimit) penalty - effectiveLimit - BIG_ONE else BIG_ZERO
        } else {
            if (pivotWeight == BIG_ZERO) return false
            val slack = effectiveLimit - penalty
            if (pivotWeight > slack) pivotWeight - slack - BIG_ONE else BIG_ZERO
        }
        target.beginWideCutoff()
        var remaining = excess
        var keptNegFloor = BIG_ZERO
        for (i in byWeight.size - 1 downTo 0) {
            val k = byWeight[i]
            val role = roleOf(state, k, conflictLevel, pivotVar, pivotPos)
            if (role == Role.SKIPPED || role == Role.FOLDED_OFF) continue
            val w = bigIntOf(weights[k])
            val mag = w.abs()
            if (role == Role.OFF_BELOW && mag <= remaining) {
                remaining -= mag
                continue
            }
            target.addWideCutoffTerm(vars[k], -w)
            if (weights[k] < 0L) keptNegFloor += w
        }
        target.finishWideCutoff(-(effectiveLimit + keptNegFloor))
        return target.hasSafeActivity()
    }
}

// The overshoot a reason may leave uncited, which an exact bound can put past 64 bits; citing more stays sound.
internal fun cutoffExcess(overshoot: BigInt): Long = when {
    overshoot <= BIG_ZERO -> 0L
    overshoot.fitsLong() -> overshoot.toLongExact()
    else -> Long.MAX_VALUE
}

internal fun writeCutoffExcess(out: IntArray, at: Int, excess: Long) {
    out[at] = (excess ushr Int.SIZE_BITS).toInt()
    out[at + 1] = excess.toInt()
}

internal fun readCutoffExcess(payload: IntArray, at: Int): Long =
    (payload[at].toLong() shl Int.SIZE_BITS) or (payload[at + 1].toLong() and 0xFFFFFFFFL)
