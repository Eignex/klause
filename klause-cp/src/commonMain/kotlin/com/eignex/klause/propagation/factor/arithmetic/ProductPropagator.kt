package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.util.numeric.ceilDivOrNull
import com.eignex.klause.util.numeric.floorDivOrNull
import com.eignex.util.numbers.saturatedMul

internal class ProductPropagator(
    private val a: Int,
    private val b: Int,
    private val result: Int,
    val intVars: IntArray,
) : Propagator {

    // Propagation reads only interval corners, so interior VALUE_REMOVED wakes are skipped.
    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        collectLinearTightenAntecedents(state, intVars, excludeIdx = -1, extraLit = 0)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (a == b) return propagateSquare(state)
        val da = state.intDomains[a]
        val db = state.intDomains[b]
        val p1 = saturatedMul(da.min, db.min)
        val p2 = saturatedMul(da.min, db.max)
        val p3 = saturatedMul(da.max, db.min)
        val p4 = saturatedMul(da.max, db.max)
        val pLo = minOf(minOf(p1, p2), minOf(p3, p4))
        val pHi = maxOf(maxOf(p1, p2), maxOf(p3, p4))
        if (!tightenRange(state, result, pLo, pHi) { state.composeIntVarAtomAntecedents(a, b) }) return false

        val dr = state.intDomains[result]
        val dbAfter = state.intDomains[b]
        if (!reverseNarrow(state, target = a, divisorDomain = dbAfter, r = dr)) return false
        val daAfter = state.intDomains[a]
        if (!reverseNarrow(state, target = b, divisorDomain = daAfter, r = state.intDomains[result])) return false

        val drFinal = state.intDomains[result]
        return 0L in drFinal.min..drFinal.max || (stepPastZero(state, a) && stepPastZero(state, b))
    }

    // A zero result is ruled out, so an operand bound sitting on zero steps past it: the step rests on
    // the result's bounds and on that operand bound.
    private fun stepPastZero(state: PropagationState, operand: Int): Boolean {
        val domain = state.intDomains[operand]
        if (domain.min != 0L && domain.max != 0L) return true
        val antecedents = state.composeIntVarAtomAntecedents(result, operand)
        if (domain.min == 0L && !state.tightenIntMin(operand, 1L, antecedents)) return false
        return domain.max != 0L || state.tightenIntMax(operand, -1L, antecedents)
    }

    private fun propagateSquare(state: PropagationState): Boolean {
        val domain = state.intDomains[a]
        val first = saturatedMul(domain.min, domain.min)
        val last = saturatedMul(domain.max, domain.max)
        val lower = when {
            domain.min >= 0L -> first
            domain.max <= 0L -> last
            else -> 0L
        }
        if (!tightenRange(state, result, lower, maxOf(first, last)) { state.composeIntVarAtomAntecedents(a) }) {
            return false
        }
        val output = state.intDomains[result]
        val upperRoot = floorSquareRoot(output.max)
        val floorLower = floorSquareRoot(output.min)
        val lowerRoot = if (floorLower * floorLower == output.min) floorLower else floorLower + 1L
        val current = state.intDomains[a]
        // No root lies strictly between the two least ones, so an end in that gap moves to the far side of it.
        val lo = if (current.min > -lowerRoot) lowerRoot else -upperRoot
        val hi = if (current.max < lowerRoot) -lowerRoot else upperRoot
        return tightenRange(state, a, lo, hi) { state.composeIntVarAtomAntecedents(a, result) }
    }

    private fun floorSquareRoot(value: Long): Long {
        var lo = 0L
        var hi = minOf(value, 1L shl 32)
        while (lo < hi) {
            val middle = lo + (hi - lo + 1L) / 2L
            if (middle <= value / middle) lo = middle else hi = middle - 1L
        }
        return lo
    }

    private fun reverseNarrow(state: PropagationState, target: Int, divisorDomain: IntDomain, r: IntDomain): Boolean {
        if (0L in divisorDomain.min..divisorDomain.max) return true
        if (divisorDomain.min == divisorDomain.max) {
            return narrowByDivisor(state, target, divisorDomain.min, r)
        }
        val rLo = r.min
        val rHi = r.max
        val dLo = divisorDomain.min
        val dHi = divisorDomain.max
        var tLo = Long.MAX_VALUE
        var tHi = Long.MIN_VALUE
        // Only `Long.MIN_VALUE / -1` escapes signed 64-bit range (exact quotient is `Long.MAX_VALUE + 1`):
        // it cannot lower `tLo`, and raises `tHi` to `Long.MAX_VALUE`.
        for (ri in 0..1) {
            val rn = if (ri == 0) rLo else rHi
            for (di in 0..1) {
                val dn = if (di == 0) dLo else dHi
                val c = ceilDivOrNull(rn, dn)
                val f = floorDivOrNull(rn, dn) ?: Long.MAX_VALUE
                if (c != null && c < tLo) tLo = c
                if (f > tHi) tHi = f
            }
        }
        if (tLo > tHi) return false
        return tightenRange(state, target, tLo, tHi) {
            state.composeIntVarAtomAntecedents(if (target == a) b else a, result)
        }
    }

    private fun narrowByDivisor(state: PropagationState, target: Int, divisor: Long, r: IntDomain): Boolean {
        val loNum = if (divisor > 0) r.min else r.max
        val hiNum = if (divisor > 0) r.max else r.min
        // `loNum == Long.MIN_VALUE && divisor == -1` requires `target >= Long.MAX_VALUE + 1`, which has no
        // signed 64-bit solution; `hiNum == Long.MIN_VALUE && divisor == -1` leaves `target` uncapped above.
        val lo = ceilDivOrNull(loNum, divisor)
        val hi = floorDivOrNull(hiNum, divisor) ?: Long.MAX_VALUE
        if (lo == null || lo > hi) return false
        return tightenRange(state, target, lo, hi) {
            state.composeIntVarAtomAntecedents(if (target == a) b else a, result)
        }
    }
}

internal inline fun tightenRange(
    state: PropagationState,
    v: Int,
    lo: Long,
    hi: Long,
    reason: () -> IntArray?,
): Boolean {
    val d = state.intDomains[v]
    if (lo <= d.min && hi >= d.max) return true
    val ant = reason()
    // A saturated corner bound is still sound; the mutator no-ops when it does not constrain the domain.
    if (lo > d.min && !state.tightenIntMin(v, lo, ant)) return false
    if (hi < state.intDomains[v].max && !state.tightenIntMax(v, hi, ant)) return false
    return true
}
