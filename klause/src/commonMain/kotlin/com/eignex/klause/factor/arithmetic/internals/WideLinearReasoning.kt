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

// The bounds behind one side of the activity range, excluding term `excludeIdx`, after `auxLit` and `premises`. Root
// bounds drop out.
internal fun wideSideReason(
    state: PropagationState,
    vars: IntArray,
    coeffs: Array<BigInt>,
    useLo: Boolean,
    excludeIdx: Int,
    auxLit: Int?,
    premises: IntArray? = null,
): IntArray? {
    val out = IntArrayList()
    if (auxLit != null) out.add(auxLit)
    premises?.forEach { out.add(it) }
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

// `auxLit` joins every antecedent; null for an unreified row, since 0 is a valid literal. `premises` join the bound
// antecedents only, so an NE row takes none.
internal fun wideEnforceRow(
    state: PropagationState,
    vars: IntArray,
    coeffs: Array<BigInt>,
    op: LinearOp,
    bound: BigInt,
    auxLit: Int?,
    premises: IntArray? = null,
): Boolean = wideEnforceInterval(
    state, vars, coeffs,
    lower = if (op == LinearOp.GE || op == LinearOp.EQ) bound else null,
    upper = if (op == LinearOp.LE || op == LinearOp.EQ) bound else null,
    excluded = bound.takeIf { op == LinearOp.NE },
    auxLit,
    premises,
)

internal fun wideEnforceInterval(
    state: PropagationState,
    vars: IntArray,
    coeffs: Array<BigInt>,
    lower: BigInt?,
    upper: BigInt?,
    excluded: BigInt? = null,
    auxLit: Int? = null,
    premises: IntArray? = null,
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
    val includeAux = auxLit != null
    val reasonFree = state.currentLevel == 0 && !includeAux && premises == null

    // An NE deduction reads every other term pinned, so both bounds.
    fun ant(i: Int): IntArray? =
        if (reasonFree) null else collectLinearTightenAntecedents(state, vars, i, auxLit ?: 0, includeAux)

    // A bound from the `≤` side reads the other terms' least contributions, from the `≥` side their greatest.
    fun sideAnt(i: Int, useLo: Boolean): IntArray? =
        if (reasonFree) null else wideSideReason(state, vars, coeffs, useLo, i, auxLit, premises)
    if (excluded != null) {
        if (sumLo == excluded && sumHi == excluded) return false
        for (i in 0 until n) {
            val c = coeffs[i]
            if (c == BIG_ZERO) continue
            val other = sumLo - termLo[i]
            if (other != sumHi - termHi[i]) continue // actionable only when every other term is pinned
            val rhs = excluded - other
            val forbidden = integralQuotientOrNull(rhs, c) ?: continue
            val v = vars[i]
            if (forbidden !in state.intDomains[v]) continue
            if (!state.excludeIntValue(v, forbidden, ant(i))) return false
        }
        return true
    }
    for (i in 0 until n) {
        val c = coeffs[i]
        if (c == BIG_ZERO) continue
        val v = vars[i]
        if (upper != null) {
            val slack = upper - (sumLo - termLo[i])
            val ok = if (c > BIG_ZERO) {
                tightenMaxIfFits(state, v, floorDiv(slack, c)) { sideAnt(i, useLo = true) }
            } else {
                tightenMinIfFits(state, v, ceilDiv(slack, c)) { sideAnt(i, useLo = true) }
            }
            if (!ok) return false
        }
        if (lower != null) {
            val needed = lower - (sumHi - termHi[i])
            val ok = if (c > BIG_ZERO) {
                tightenMinIfFits(state, v, ceilDiv(needed, c)) { sideAnt(i, useLo = false) }
            } else {
                tightenMaxIfFits(state, v, floorDiv(needed, c)) { sideAnt(i, useLo = false) }
            }
            if (!ok) return false
        }
    }
    return true
}

// A derived max ≥ Long.MAX cannot bind a Long domain, so skipping it is exact; below that it fits a Long
// (a non-refuted row never derives a max below the variable's current min, so it stays ≥ Long.MIN).
private inline fun tightenMaxIfFits(
    state: PropagationState,
    v: Int,
    newMax: BigInt,
    ant: () -> IntArray?,
): Boolean {
    if (newMax >= LONG_MAX) return true
    val bound = newMax.toLongExact()
    if (bound >= state.intDomains[v].max) return true
    return state.tightenIntMax(v, bound, ant())
}

private inline fun tightenMinIfFits(
    state: PropagationState,
    v: Int,
    newMin: BigInt,
    ant: () -> IntArray?,
): Boolean {
    if (newMin <= LONG_MIN) return true
    val bound = newMin.toLongExact()
    if (bound <= state.intDomains[v].min) return true
    return state.tightenIntMin(v, bound, ant())
}

internal fun integralQuotientOrNull(value: BigInt, divisor: BigInt): Long? {
    if (divisor == BIG_ZERO) return null
    val quotient = value / divisor
    return if (quotient * divisor == value && quotient.fitsLong()) quotient.toLongExact() else null
}
