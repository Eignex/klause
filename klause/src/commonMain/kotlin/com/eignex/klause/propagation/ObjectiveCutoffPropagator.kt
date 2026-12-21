package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.arithmetic.WideLinearPropagator
import com.eignex.klause.factor.arithmetic.internals.collectLinearDirAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearLiftedAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.arithmetic.internals.explainLinearBound
import com.eignex.klause.factor.arithmetic.internals.linearSumRange
import com.eignex.klause.factor.arithmetic.internals.propagateLinearInterval
import com.eignex.klause.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

/**
 * A minimize session's incumbent cutoff `Σ weights(k)·bool(boolVars(k)) + Σ coefficients(j)·int(intVars(j)) ≤ bound`,
 * held as one permanent row. It holds nothing until the first [tighten], and the bound only tightens. No reason reads
 * the bound: each cites term bounds and lifting slack alone, so it stays valid under every tighter bound. A row
 * with Boolean terms runs the mixed pass, whose integer share is empty for an all-Boolean objective: zero activity
 * and no reason literals, so its reasons are the Boolean terms off their minimizing value.
 */
internal class ObjectiveCutoffPropagator(
    override val boolVars: IntArray,
    private val weights: LongArray,
    override val intVars: IntArray,
    private val coefficients: LongArray,
) : LearnedPropagator {
    init {
        require(boolVars.isNotEmpty() || intVars.isNotEmpty())
    }

    var bound: BigInt? = null
        private set

    // An integer-only row is the Linear factor's own propagator at the current bound, at the width the bound needs.
    internal var linear: LinearPropagator? = null
        private set
    internal var wide: WideLinearPropagator? = null
        private set

    // A mixed row runs in words while `|bound| + Σ |weights|` fits, so the Boolean share of the activity and the
    // integer terms' bound never overflow; otherwise it runs in exact arithmetic.
    private var compact = false
    private var compactBound = 0L

    private val wideCoefficients: Array<BigInt> by lazy(LazyThreadSafetyMode.NONE) {
        Array(coefficients.size) { bigIntOf(coefficients[it]) }
    }
    private val weightMagnitude: BigInt = weights.fold(BIG_ZERO) { total, w -> total + bigIntOf(w).abs() }
    private val terms = CutoffBoolTerms(boolVars, weights)

    val integerOnly: Boolean get() = boolVars.isEmpty()

    // The least activity reads the minimum of a positive term and the maximum of a negative one.
    override val initialIntEventWatches: IntArray = IntArray(intVars.size) {
        IntEvent.pack(intVars[it], if (coefficients[it] > 0L) IntEvent.LB_RAISED else IntEvent.UB_LOWERED)
    }

    // A Boolean term raises the least activity when it leaves its minimizing value, which falsifies this literal.
    override val initialBoolWatchers: IntArray = IntArray(boolVars.size) { minimizingLiteral(it) }

    private fun minimizingLiteral(k: Int): Int = terms.minimizingLiteral(k)

    /** Hold `activity ≤ next`; false when [next] does not tighten the bound in force. */
    fun tighten(next: BigInt): Boolean {
        val current = bound
        if (current != null && next >= current) return false
        bound = next
        if (integerOnly) {
            if (next.fitsLong()) {
                linear =
                    LinearPropagator(emptyIntArray(), intVars, coefficients, intVars, LinearOp.LE, next.toLongExact())
                wide = null
            } else {
                linear = null
                wide = WideLinearPropagator(intVars, intVars, wideCoefficients, LinearOp.LE, next)
            }
        } else {
            compact = (next.abs() + weightMagnitude).fitsLong()
            if (compact) compactBound = next.toLongExact()
        }
        return true
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (bound == null) return true
        linear?.let { return it.propagate(state, factorId) }
        wide?.let { return it.propagate(state, factorId) }
        return if (compact) propagateMixed(state, factorId) else propagateExact(state)
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        linear?.let { return it.conflictReason(state, factorId) }
        wide?.let { return it.conflictReason(state, factorId) }
        if (compact) return mixedConflictReason(state)
        val overshoot = exactMinimum(state, polled = false) - checkNotNull(bound) - BIG_ONE
        return exactReason(state, -1, -1, cutoffExcess(overshoot))
    }

    // Integer targets carry the Linear helper's payload; their bound read every Boolean term, so each is cited. A
    // Boolean target carries its term and the overshoot its Boolean premises may leave uncited.
    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray? {
        val boolTarget = if (payload.size == BOOL_TARGET_PAYLOAD) payload[0] else -1
        val linearPayload = if (boolTarget < 0) payload else MIN_SIDE_PAYLOAD
        val integers = explainLinearBound(state, coefficients, intVars, linearPayload, atTrail, atLevel)
        if (integerOnly) return integers
        val out = IntArrayList()
        integers?.let { for (literal in it) out.add(literal) }
        val excess = if (boolTarget < 0) 0L else readCutoffExcess(payload, 1)
        terms.premises(state, atTrail, atLevel, boolTarget, excess, out)
        return out.toIntArray()
    }

    // A reason built now: every term set at the current decision level stays cited.
    private fun boolPremises(state: PropagationState, excluded: Int, excess: Long, out: IntArrayList): Long =
        terms.premises(state, -1, state.levelToDecisionVar.size, excluded, excess, out)

    // Propagation polls cancellation per term; a conflict reason, built during analysis, only counts work.
    private fun boolMinimum(state: PropagationState, polled: Boolean): Long {
        var total = 0L
        for (k in boolVars.indices) {
            if (polled) state.checkFiniteWork() else state.work++
            val w = weights[k]
            total += when (state.boolValues[boolVars[k]]) {
                true -> w
                false -> 0L
                null -> if (w < 0L) w else 0L
            }
        }
        return total
    }

    private fun propagateMixed(state: PropagationState, factorId: Int): Boolean {
        val upper = compactBound - boolMinimum(state, polled = true)
        if (!propagateLinearInterval(state, coefficients, intVars, 0L, upper, hasLower = false, hasUpper = true,
                factorId = factorId)
        ) return false
        // Tightening reads the other side of each term, so the integer minimum is the one the pass started from. A
        // minimum past 64 bits skips the Boolean pass, as the Linear helper skips its tightenings; it re-runs once the
        // domains narrow.
        val slack = integerMinimum(state)?.let { subExactOrNull(upper, it) } ?: return true
        val rootFact = state.currentLevel == 0
        for (k in boolVars.indices) {
            state.checkFiniteWork()
            val v = boolVars[k]
            if (state.boolValues[v] != null) continue
            val w = weights[k]
            val magnitude = if (w < 0L) -w else w
            if (magnitude <= slack) continue
            val reason = if (rootFact) null else state.lazyReasonSlots(BOOL_TARGET_PAYLOAD, factorId).also {
                it[LAZY_PAYLOAD] = k
                writeCutoffExcess(it, LAZY_PAYLOAD + 1, magnitude - slack - 1)
            }
            if (!state.pinBool(v, w < 0L, reason)) return false
        }
        return true
    }

    private fun integerMinimum(state: PropagationState): Long? {
        var total = 0L
        for (j in intVars.indices) {
            state.work++
            val d = state.intDomains[intVars[j]]
            val c = coefficients[j]
            val term = mulExactOrNull(c, if (c > 0L) d.min else d.max) ?: return null
            total = addExactOrNull(total, term) ?: return null
        }
        return total
    }

    // As the Linear factor's `≤` reason, over the integer terms, beside the Boolean terms off their minimizing value.
    // The Boolean terms left uncited spend part of the overshoot; the integer terms lift only by what remains.
    private fun mixedConflictReason(state: PropagationState): IntArray {
        val out = IntArrayList()
        val upper = compactBound - boolMinimum(state, polled = false)
        val range = linearSumRange(state, coefficients, intVars)
        val unbounded = range[0] == Long.MIN_VALUE && range[1] == Long.MAX_VALUE
        val overshoot = if (unbounded) -1L else range[0] - upper - 1
        val slack = overshoot - boolPremises(state, -1, if (overshoot < 0) 0L else overshoot, out)
        val integers = when {
            unbounded -> collectLinearTightenAntecedents(state, intVars, excludeIdx = -1, extraLit = 0)
            slack < 0 ->
                collectLinearDirAntecedents(state, coefficients, intVars, excludeIdx = -1, extraLit = 0, useLo = true)
            else -> collectLinearLiftedAntecedents(state, coefficients, intVars, useLo = true, slack = slack)
        }
        integers?.let { for (literal in it) out.add(literal) }
        return out.toIntArray()
    }

    // Every operand is a BigInt. A derived integer bound beyond 64 bits cannot constrain a word domain, so skipping
    // it is exact.
    private fun propagateExact(state: PropagationState): Boolean {
        val limit = checkNotNull(bound)
        val minimum = exactMinimum(state, polled = true)
        if (minimum > limit) return false
        val slack = limit - minimum
        val rootFact = state.currentLevel == 0
        for (j in intVars.indices) {
            state.checkFiniteWork()
            val v = intVars[j]
            val d = state.intDomains[v]
            val c = coefficients[j]
            val step = slack / wideCoefficients[j].abs()
            if (c > 0L) {
                val next = bigIntOf(d.min) + step
                if (!next.fitsLong() || next.toLongExact() >= d.max) continue
                val reason = if (rootFact) null else exactReason(state, j, -1, 0L)
                if (!state.tightenIntMax(v, next.toLongExact(), reason)) return false
            } else {
                val next = bigIntOf(d.max) - step
                if (!next.fitsLong() || next.toLongExact() <= d.min) continue
                val reason = if (rootFact) null else exactReason(state, j, -1, 0L)
                if (!state.tightenIntMin(v, next.toLongExact(), reason)) return false
            }
        }
        for (k in boolVars.indices) {
            state.checkFiniteWork()
            val v = boolVars[k]
            val magnitude = bigIntOf(weights[k]).abs()
            if (state.boolValues[v] != null || magnitude <= slack) continue
            val reason = if (rootFact) null else exactReason(state, -1, k, cutoffExcess(magnitude - slack - BIG_ONE))
            if (!state.pinBool(v, weights[k] < 0L, reason)) return false
        }
        return true
    }

    // Propagation polls cancellation per term; a conflict reason, built during analysis, only counts work.
    private fun exactMinimum(state: PropagationState, polled: Boolean): BigInt {
        var minimum = BIG_ZERO
        for (k in boolVars.indices) {
            if (polled) state.checkFiniteWork() else state.work++
            val w = weights[k]
            when (state.boolValues[boolVars[k]]) {
                true -> minimum += bigIntOf(w)
                false -> Unit
                null -> if (w < 0L) minimum += bigIntOf(w)
            }
        }
        for (j in intVars.indices) {
            if (polled) state.checkFiniteWork() else state.work++
            val d = state.intDomains[intVars[j]]
            val c = coefficients[j]
            minimum += wideCoefficients[j] * bigIntOf(if (c > 0L) d.min else d.max)
        }
        return minimum
    }

    // The integer terms stay cited at their least-activity bounds, so only Boolean terms spend [excess].
    private fun exactReason(state: PropagationState, excludedInt: Int, excludedBool: Int, excess: Long): IntArray {
        val out = IntArrayList()
        boolPremises(state, excludedBool, excess, out)
        wideSideReason(state, intVars, wideCoefficients, useLo = true, excludeIdx = excludedInt, auxLit = null)
            ?.let { for (literal in it) out.add(literal) }
        return out.toIntArray()
    }

    private companion object {
        // The term, then the high and low words of the overshoot its reason may leave uncited.
        const val BOOL_TARGET_PAYLOAD = 3

        // Every integer term's least-activity bound, as it stood, with no term excluded and no lifting.
        val MIN_SIDE_PAYLOAD = intArrayOf(-1, 1, 0, 0, 0, 0)
    }
}
