package com.eignex.klause.factor.arithmetic.internals

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.util.linearRowExtrema
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

// Every operand is a BigInt, so nothing overflows. A derived bound beyond the `Long` range cannot constrain a
// `Long` domain, so skipping it is exact.

private val LONG_MAX = bigIntOf(Long.MAX_VALUE)
private val LONG_MIN = bigIntOf(Long.MIN_VALUE)

// The bounds behind one side of the activity range, excluding term [excludeIdx]. Root bounds drop out.
internal fun wideSideReason(
    state: PropagationState,
    vars: IntArray,
    coeffs: Array<BigInt>,
    useLo: Boolean,
    excludeIdx: Int,
    auxLit: Int?,
): IntArray? {
    val out = IntArrayList()
    if (auxLit != null) out.add(auxLit)
    for (j in vars.indices) {
        if (j == excludeIdx || coeffs[j] == BIG_ZERO) continue
        val v = vars[j]
        val d = state.intDomains[v]
        val root = state.rootDomains[v]
        val citeMin = useLo == (coeffs[j] > BIG_ZERO)
        val lit = when {
            citeMin && d.min > root.min -> Lit.make(state.atomVarGe(v, d.min), false)
            !citeMin && d.max < root.max -> Lit.make(state.atomVarLe(v, d.max), false)
            else -> Lit.NONE
        }
        if (lit != Lit.NONE && !out.contains(lit)) out.add(lit)
    }
    return if (out.size == 0) null else out.toIntArray()
}

internal fun wideSumRange(state: PropagationState, vars: IntArray, coeffs: Array<BigInt>): Pair<BigInt, BigInt> =
    linearRowExtrema(
        size = vars.size,
        initial = BIG_ZERO,
        coefficient = { coeffs[it] },
        bounds = { state.intDomains[vars[it]] },
        nonNegative = { it >= BIG_ZERO },
        endpoint = { domain, upper -> if (upper) domain.max else domain.min },
        addProduct = { sum, coefficient, bound -> sum + coefficient * bigIntOf(bound) },
        finish = { minimum, maximum -> minimum to maximum },
    )

internal fun wideAlwaysHolds(op: LinearOp, sumLo: BigInt, sumHi: BigInt, bound: BigInt): Boolean = when (op) {
    LinearOp.LE -> sumHi <= bound
    LinearOp.GE -> sumLo >= bound
    LinearOp.EQ -> sumLo == bound && sumHi == bound
    LinearOp.NE -> sumHi < bound || sumLo > bound
}

internal fun wideNeverHolds(op: LinearOp, sumLo: BigInt, sumHi: BigInt, bound: BigInt): Boolean = when (op) {
    LinearOp.LE -> sumLo > bound
    LinearOp.GE -> sumHi < bound
    LinearOp.EQ -> sumLo > bound || sumHi < bound
    LinearOp.NE -> sumLo == bound && sumHi == bound
}

// [auxLit] joins every antecedent; null for an unreified row, since 0 is a valid literal.
internal fun wideEnforceRow(
    state: PropagationState,
    vars: IntArray,
    coeffs: Array<BigInt>,
    op: LinearOp,
    bound: BigInt,
    auxLit: Int?,
): Boolean = wideEnforceInterval(
    state, vars, coeffs,
    lower = if (op == LinearOp.GE || op == LinearOp.EQ) bound else null,
    upper = if (op == LinearOp.LE || op == LinearOp.EQ) bound else null,
    excluded = bound.takeIf { op == LinearOp.NE },
    auxLit,
)

internal fun wideEnforceInterval(
    state: PropagationState,
    vars: IntArray,
    coeffs: Array<BigInt>,
    lower: BigInt?,
    upper: BigInt?,
    excluded: BigInt? = null,
    auxLit: Int? = null,
): Boolean {
    if (lower != null && upper != null && lower > upper) return false
    val n = vars.size
    val termLo = Array(n) { BIG_ZERO }
    val termHi = Array(n) { BIG_ZERO }
    var sumLo = BIG_ZERO
    var sumHi = BIG_ZERO
    for (i in 0 until n) {
        val d = state.intDomains[vars[i]]
        val c = coeffs[i]
        val a = c * bigIntOf(d.min)
        val b = c * bigIntOf(d.max)
        val lo = if (a <= b) a else b
        val hi = if (a <= b) b else a
        termLo[i] = lo
        termHi[i] = hi
        sumLo += lo
        sumHi += hi
    }
    if ((upper != null && sumLo > upper) || (lower != null && sumHi < lower)) return false
    val rootFact = state.currentLevel == 0
    val includeAux = auxLit != null

    // An NE deduction reads every other term pinned, so both bounds.
    fun ant(i: Int): IntArray? =
        if (rootFact && !includeAux) null else collectLinearTightenAntecedents(state, vars, i, auxLit ?: 0, includeAux)

    // A bound from the `≤` side reads the other terms' least contributions, from the `≥` side their greatest.
    fun sideAnt(i: Int, useLo: Boolean): IntArray? =
        if (rootFact && !includeAux) null else wideSideReason(state, vars, coeffs, useLo, i, auxLit)
    if (excluded != null) {
        if (sumLo == excluded && sumHi == excluded) return false
        for (i in 0 until n) {
            val c = coeffs[i]
            if (c == BIG_ZERO) continue
            val other = sumLo - termLo[i]
            if (other != sumHi - termHi[i]) continue // actionable only when every other term is pinned
            val rhs = excluded - other
            val forbidden = integralQuotientOrNull(rhs, c) ?: continue
            if (!state.excludeIntValue(vars[i], forbidden, ant(i))) return false
        }
        return true
    }
    for (i in 0 until n) {
        val c = coeffs[i]
        if (c == BIG_ZERO) continue
        val v = vars[i]
        if (upper != null) {
            val a = sideAnt(i, useLo = true)
            val slack = upper - (sumLo - termLo[i])
            val ok = if (c > BIG_ZERO) {
                tightenMaxIfFits(state, v, floorDiv(slack, c), a)
            } else {
                tightenMinIfFits(state, v, ceilDiv(slack, c), a)
            }
            if (!ok) return false
        }
        if (lower != null) {
            val a = sideAnt(i, useLo = false)
            val needed = lower - (sumHi - termHi[i])
            val ok = if (c > BIG_ZERO) {
                tightenMinIfFits(state, v, ceilDiv(needed, c), a)
            } else {
                tightenMaxIfFits(state, v, floorDiv(needed, c), a)
            }
            if (!ok) return false
        }
    }
    return true
}

// A derived max ≥ Long.MAX cannot bind a Long domain, so skipping it is exact; below that it fits a Long
// (a non-refuted row never derives a max below the variable's current min, so it stays ≥ Long.MIN).
private fun tightenMaxIfFits(state: PropagationState, v: Int, newMax: BigInt, ant: IntArray?): Boolean {
    if (newMax >= LONG_MAX) return true
    return state.tightenIntMax(v, newMax.toLongExact(), ant)
}

private fun tightenMinIfFits(state: PropagationState, v: Int, newMin: BigInt, ant: IntArray?): Boolean {
    if (newMin <= LONG_MIN) return true
    return state.tightenIntMin(v, newMin.toLongExact(), ant)
}

internal fun integralQuotientOrNull(value: BigInt, divisor: BigInt): Long? {
    if (divisor == BIG_ZERO) return null
    val quotient = value / divisor
    return if (quotient * divisor == value && quotient.fitsLong()) quotient.toLongExact() else null
}
