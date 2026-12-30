package com.eignex.klause.factor.arithmetic.internals

import com.eignex.klause.factor.arithmetic.IndicatedLinearPropagator
import com.eignex.klause.factor.arithmetic.LinearIntervalPropagator
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.currentBoundLiteral
import com.eignex.klause.propagation.factorAt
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
        val lit = state.currentBoundLiteral(vars[j], upper = useLo != (coeffs[j] > BIG_ZERO))
        if (lit != Lit.NONE && !out.contains(lit)) out.add(lit)
    }
    return if (out.size == 0) null else out.toIntArray()
}

internal fun wideSumRange(
    state: PropagationState,
    vars: IntArray,
    coeffs: Array<BigInt>,
    domains: Array<IntDomain> = state.intDomains,
    constant: BigInt = BIG_ZERO,
): Pair<BigInt, BigInt> =
    linearRowExtrema(
        size = vars.size,
        initial = constant,
        coefficient = { coeffs[it] },
        bounds = { domains[vars[it]] },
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
    val fid = state.currentFactor
    val owner = if (fid >= 0) state.factorAt(fid) else null
    // A composite factor can run several rows or own a pair witness in the same slot.
    val standalone = owner is LinearPropagator || owner is LinearIntervalPropagator
    val progress = if (standalone) state.refPayload[fid] as? WideProgress else null
    val scan = progress?.resume(state) ?: WideScan(vars, coeffs, lower, upper, excluded, auxLit, premises,
        interruptible = standalone || owner == null)
    return try {
        val ok = scan.enforce(state)
        progress?.restore()
        ok
    } catch (stop: FinitePropagationInterrupted) {
        if (standalone) {
            val slot = progress ?: WideProgress().also { state.refPayload[fid] = it }
            slot.park(state, scan)
        }
        throw stop
    }
}

@Suppress("LongParameterList")
internal fun widePropagateIndicated(
    state: PropagationState,
    vars: IntArray,
    coeffs: Array<BigInt>,
    factorId: Int,
    resumable: Boolean,
    onRange: (sumLo: BigInt, sumHi: BigInt, settleReason: (Boolean?) -> IntArray?) -> Boolean?,
    onUnsettled: () -> Boolean?,
    effectiveOp: LinearOp?,
    effectiveBound: BigInt,
    cause: Int,
): Boolean {
    val owner = if (factorId in 0 until state.totalFactorCount) state.factorAt(factorId) else null
    val ownsSlot = resumable && owner is IndicatedLinearPropagator
    val progress = if (ownsSlot) state.refPayload[factorId] as? WideProgress else null
    val direct = factorId < 0 && state.currentFactor < 0
    val scan = progress?.resume(state) ?: WideScan(
        vars, coeffs, lower = null, upper = null, excluded = null, auxLit = null, premises = null,
        interruptible = ownsSlot || direct,
    )
    return try {
        scan.sum(state)
        val settled = if (!scan.enforcing) {
            settleOrStartIndicatedWide(
                state, scan, onRange, onUnsettled, effectiveOp, effectiveBound, cause,
            )
        } else {
            null
        }
        val ok = settled ?: scan.enforceTerms(state)
        progress?.restore()
        ok
    } catch (stop: FinitePropagationInterrupted) {
        if (ownsSlot) {
            val slot = progress ?: WideProgress().also { state.refPayload[factorId] = it }
            slot.park(state, scan)
        }
        throw stop
    }
}

@Suppress("LongParameterList")
private fun settleOrStartIndicatedWide(
    state: PropagationState,
    scan: WideScan,
    onRange: (sumLo: BigInt, sumHi: BigInt, settleReason: (Boolean?) -> IntArray?) -> Boolean?,
    onUnsettled: () -> Boolean?,
    effectiveOp: LinearOp?,
    effectiveBound: BigInt,
    cause: Int,
): Boolean? {
    val decided = onRange(scan.sumLo, scan.sumHi) { side -> scan.settleReason(state, side) } ?: onUnsettled()
    return when {
        decided != null -> decided
        effectiveOp == null -> true
        else -> {
            scan.configure(
                lower = if (effectiveOp == LinearOp.GE || effectiveOp == LinearOp.EQ) effectiveBound else null,
                upper = if (effectiveOp == LinearOp.LE || effectiveOp == LinearOp.EQ) effectiveBound else null,
                excluded = effectiveBound.takeIf { effectiveOp == LinearOp.NE },
                auxLit = cause,
            )
            scan.enforcing = true
            null
        }
    }
}

// Another fire can narrow a scanned domain while this row waits. Undo can widen it even at the same trail depth.
// Trail the slot rather than the products so a finished pass releases its storage.
private class WideProgress : Trailed {
    private var pending: WideScan? = null
    private var trail = 0
    private var propagations = 0L
    private var level = 0
    private var dirty = 0
    private var boolPins = 0

    fun resume(state: PropagationState): WideScan? {
        if (state.undo.size != trail || state.propagations != propagations || state.currentLevel != level ||
            state.boolPinOrder.size != boolPins || (!state.undoLogging && state.dirtyInts.size != dirty)
        ) {
            restore()
        }
        return pending
    }

    fun park(state: PropagationState, scan: WideScan) {
        if (pending == null && state.undoLogging) state.logReversible(this)
        pending = scan
        trail = state.undo.size
        propagations = state.propagations
        level = state.currentLevel
        dirty = state.dirtyInts.size
        boolPins = state.boolPinOrder.size
    }

    override fun restore() {
        pending = null
    }
}

private class WideScan(
    private val vars: IntArray,
    private val coeffs: Array<BigInt>,
    private var lower: BigInt?,
    private var upper: BigInt?,
    private var excluded: BigInt?,
    private var auxLit: Int?,
    private val premises: IntArray?,
    private val interruptible: Boolean,
) {
    private val termLo = ArrayList<BigInt>()
    private val termHi = ArrayList<BigInt>()
    var sumLo = BIG_ZERO
    var sumHi = BIG_ZERO
    var enforcing = false
    private var aboveRoot = 0
    private var next = 0
    private var pendingReason: ReasonLiterals? = null
    private var cited = 0

    fun configure(lower: BigInt?, upper: BigInt?, excluded: BigInt?, auxLit: Int?) {
        this.lower = lower
        this.upper = upper
        this.excluded = excluded
        this.auxLit = auxLit
    }

    private fun visit(state: PropagationState) {
        if (interruptible) {
            state.checkFiniteWork()
        } else {
            // A composite fire must not keep restarting its first row on every short grant.
            state.finiteWork.check()
            state.work++
        }
    }

    fun sum(state: PropagationState) {
        while (termLo.size < vars.size) {
            visit(state)
            val i = termLo.size
            val d = state.intDomains[vars[i]]
            val c = coeffs[i]
            val a = c * bigIntOf(d.min)
            val b = c * bigIntOf(d.max)
            val lo = if (a <= b) a else b
            val hi = if (a <= b) b else a
            termLo.add(lo)
            termHi.add(hi)
            sumLo += lo
            sumHi += hi
            if (state.intLevel[vars[i]] > 0) aboveRoot++
        }
    }

    fun enforce(state: PropagationState): Boolean {
        sum(state)
        return enforceTerms(state)
    }

    fun enforceTerms(state: PropagationState): Boolean {
        val hi = upper
        val lo = lower
        val ex = excluded
        if ((hi != null && sumLo > hi) || (lo != null && sumHi < lo)) return false
        if (ex != null && sumLo == ex && sumHi == ex) return false
        while (next < vars.size) {
            // A suspended reason already paid for its term. A completed side is a no-op on retry.
            if (pendingReason == null) visit(state)
            if (coeffs[next] != BIG_ZERO && !enforceTerm(state, next)) return false
            next++
        }
        return true
    }

    fun settleReason(state: PropagationState, useLo: Boolean?): IntArray? = reason(state, i = -1, useLo = useLo)

    private fun enforceTerm(state: PropagationState, i: Int): Boolean {
        val ex = excluded
        if (ex != null) {
            val other = sumLo - termLo[i]
            if (other != sumHi - termHi[i]) return true
            val forbidden = integralQuotientOrNull(ex - other, coeffs[i]) ?: return true
            val v = vars[i]
            return forbidden !in state.intDomains[v] || state.excludeIntValue(v, forbidden, reason(state, i, null))
        }
        val hi = upper
        val lo = lower
        if (hi != null && !enforceSide(state, i, hi - (sumLo - termLo[i]), useLo = true)) return false
        return lo == null || enforceSide(state, i, lo - (sumHi - termHi[i]), useLo = false)
    }

    private fun enforceSide(state: PropagationState, i: Int, room: BigInt, useLo: Boolean): Boolean {
        val c = coeffs[i]
        return if (useLo == (c > BIG_ZERO)) {
            tightenMaxIfFits(state, vars[i], floorDiv(room, c)) { reason(state, i, useLo) }
        } else {
            tightenMinIfFits(state, vars[i], ceilDiv(room, c)) { reason(state, i, useLo) }
        }
    }

    // A disequality needs both bounds of each pinned term. A side needs only the endpoint used in its sum.
    private fun reason(state: PropagationState, i: Int, useLo: Boolean?): IntArray? {
        val aux = auxLit
        if (state.currentLevel == 0 && aux == null && premises == null && (i >= 0 || !state.undoLogging)) return null
        val out = pendingReason ?: ReasonLiterals().also {
            if (aux != null) it.add(aux)
            if (useLo != null) it.addAll(premises)
            pendingReason = it
        }
        val omitRoot = aboveRoot > (if (i >= 0 && state.intLevel[vars[i]] > 0) 1 else 0)
        while (cited < vars.size) {
            visit(state)
            val j = cited++
            if (j == i) continue
            val v = vars[j]
            if (useLo == null) {
                if (omitRoot && state.intLevel[v] <= 0) continue
                out.add(state.currentBoundLiteral(v, upper = false))
                out.add(state.currentBoundLiteral(v, upper = true))
            } else if (coeffs[j] != BIG_ZERO) {
                out.add(state.currentBoundLiteral(v, upper = useLo != (coeffs[j] > BIG_ZERO)))
            }
        }
        pendingReason = null
        cited = 0
        return out.literalsOrNull()
    }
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
