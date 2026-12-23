package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.arithmetic.internals.collectLinearDirAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearLiftedAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.arithmetic.internals.explainLinearBound
import com.eignex.klause.factor.arithmetic.internals.linearLazyReason
import com.eignex.klause.factor.arithmetic.internals.linearSumRange
import com.eignex.klause.factor.arithmetic.internals.propagateLinearInterval
import com.eignex.klause.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.storage.borrowBackingArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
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
) : LearnedPropagator, IntEventAdvisor {
    init {
        require(boolVars.isNotEmpty() || intVars.isNotEmpty())
    }

    var bound: BigInt? = null
        private set

    private val row = CutoffRowTerms(CutoffBoolTerms(boolVars, weights), intVars, coefficients)

    // Under a repair binding, the row's residual over the terms the binding left free; see [bindResidual].
    private var residual: CutoffRowTerms? = null

    // Each row term's index among the residual's terms, -1 for a term the binding fixed; read while [residual] is set.
    private val boolSlot = IntArray(boolVars.size)
    private val intSlot = IntArray(intVars.size)

    // An integer-only row is the Linear factor's own propagator over the whole row at the current bound, at the width
    // the bound needs. Integer row learning reads it as the row's source, so its terms stay those reasons name.
    internal val linear: LinearPropagator? get() = row.linear

    val integerOnly: Boolean get() = boolVars.isEmpty()

    // Loads an all-Boolean cutoff as `Σ |weights(k)|·minimizingLiteral(k) ≥ Σ |weights| − (bound − floor)`.
    internal fun loadArithmeticReason(target: PbAccumulator, budget: ArithmeticLearningBudget): Boolean {
        if (intVars.isNotEmpty()) return false
        val current = bound ?: return false
        val terms = row.terms
        var floor = BIG_ZERO
        var magnitudes = BIG_ZERO
        val n = terms.vars.size
        budget.spend(work = n.toLong() * 2L, bytes = n.toLong() * 40L)
        val literals = IntArray(n)
        val absWeights = Array(n) { k ->
            val w = terms.weights[k]
            val bw = bigIntOf(w)
            if (w < 0L) floor += bw
            val absW = bw.abs()
            magnitudes += absW
            literals[k] = terms.minimizingLiteral(k)
            absW
        }
        val degree = magnitudes - (current - floor)
        if (degree <= BIG_ZERO) return false
        return target.loadPb(absWeights, literals, degree)
    }

    internal val activeBoolVars: IntArray get() = residual?.terms?.vars ?: boolVars

    internal val activeIntVars: IntArray get() = residual?.intVars ?: intVars

    internal fun initActivity(state: PropagationState) {
        row.initActivity(state, baseline = { state.rootDomains[it] }, initialSynced = false)
    }

    override fun advise(state: PropagationState, term: Int): Boolean {
        if (bound == null) return false
        val view = residual ?: row
        val slot = view.intSlotOf(term)
        if (slot < 0) return false
        val activity = view.intActivity ?: return true
        if (!activity.synced) return true
        state.work++
        if (!activity.advance(slot)) return false
        if (integerOnly && view.compactIntBound) return !activity.slackCovers(view.compactBound)
        return true
    }

    // The least activity reads the minimum of a positive term and the maximum of a negative one.
    override val initialIntEventWatches: IntArray = IntArray(intVars.size) {
        IntEvent.pack(intVars[it], if (coefficients[it] > 0L) IntEvent.LB_RAISED else IntEvent.UB_LOWERED)
    }

    // A Boolean term raises the least activity when it leaves its minimizing value, which falsifies this literal.
    override val initialBoolWatchers: IntArray = IntArray(boolVars.size) { row.terms.minimizingLiteral(it) }

    /** Hold `activity ≤ next`; false when [next] does not tighten the bound in force. */
    fun tighten(next: BigInt): Boolean {
        val current = bound
        if (current != null && next >= current) return false
        bound = next
        row.hold(next, integerOnly)
        residual?.hold(next, integerOnly)
        return true
    }

    /**
     * Under the binding in force, run as the residual over the terms not fixed at or below its top: the fixed terms
     * fold into the bound once, and propagation and explanation then visit the free terms alone. Nothing at or below
     * the top moves while the binding holds, and the analysis drops the fixed terms as binding facts, so every
     * deduction and reason the residual gives is the row's less those facts. Reason payloads keep naming row terms,
     * and the watches stay. The residual is built once per binding; [restoreFullRow] ends it.
     */
    fun bindResidual(state: PropagationState) {
        val rowBound = bound ?: return
        if (residual != null) return
        val top = state.bindingTop
        var fixedActivity = BIG_ZERO
        var freeBools = 0
        for (k in boolVars.indices) {
            state.work++
            val v = boolVars[k]
            val value = state.boolValues[v]
            if (value != null && state.booleanReasons.levelAt(v) <= top) {
                boolSlot[k] = -1
                if (value) fixedActivity += bigIntOf(weights[k])
            } else {
                boolSlot[k] = freeBools++
            }
        }
        var freeInts = 0
        for (j in intVars.indices) {
            state.work++
            val v = intVars[j]
            val d = state.intDomains[v]
            if (d.min == d.max && state.intLevel[v] <= top) {
                intSlot[j] = -1
                fixedActivity += bigIntOf(coefficients[j]) * bigIntOf(d.min)
            } else {
                intSlot[j] = freeInts++
            }
        }
        if (freeBools == boolVars.size && freeInts == intVars.size) return
        val boolTerm = IntArray(freeBools)
        for (k in boolVars.indices) if (boolSlot[k] >= 0) boolTerm[boolSlot[k]] = k
        val intTerm = IntArray(freeInts)
        for (j in intVars.indices) if (intSlot[j] >= 0) intTerm[intSlot[j]] = j
        val view = CutoffRowTerms(
            row.terms.restrictedTo(boolSlot, freeBools),
            IntArray(freeInts) { intVars[intTerm[it]] },
            LongArray(freeInts) { coefficients[intTerm[it]] },
            fixedActivity, boolTerm, intTerm, boolSlot, intSlot,
        )
        view.hold(rowBound, integerOnly)
        view.initActivity(state, baseline = { state.intDomains[it] }, initialSynced = true)
        residual = view
    }

    /** End the residual of [bindResidual]: the whole row runs again. */
    fun restoreFullRow() {
        residual = null
    }

    // Everything the row and a live residual retain, beside the arrays every learned row reports.
    fun sharingMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.owned(this, ROW_FIELD_BYTES, protected)
        sample.owned(weights, weights.size.toLong() * Long.SIZE_BYTES, protected)
        sample.owned(coefficients, coefficients.size.toLong() * Long.SIZE_BYTES, protected)
        sample.owned(boolSlot, boolSlot.size.toLong() * Int.SIZE_BYTES, protected)
        sample.owned(intSlot, intSlot.size.toLong() * Int.SIZE_BYTES, protected)
        bound?.let { sample.owned(it, 32L + (it.magnitudeBitLength().toLong() + 7) / 8, protected) }
        row.sharingMemory(sample, protected)
        residual?.sharingMemory(sample, protected)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (bound == null) return true
        val view = residual ?: row
        if (integerOnly) {
            val activity = view.intActivity
            if (activity != null && view.compactIntBound) {
                return propagateIntActivity(state, factorId, view, activity, view.compactBound)
            }
            view.linear?.let { return it.propagate(state, factorId) }
        }
        return if (view.compact) propagateMixed(state, factorId, view) else propagateExact(state, view)
    }

    // A residual reason with no literal rests on binding facts alone; the row's reason cites them, so the analysis
    // sees the binding refuted rather than a conflict with no reason.
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        residual?.let { view -> conflictReason(state, factorId, view)?.takeIf { it.isNotEmpty() }?.let { return it } }
        return conflictReason(state, factorId, row)
    }

    private fun conflictReason(state: PropagationState, factorId: Int, view: CutoffRowTerms): IntArray? {
        view.linear?.let { return it.conflictReason(state, factorId) }
        if (view.compact) return mixedConflictReason(state, view)
        val overshoot = exactMinimum(state, view, polled = false) - view.bound - BIG_ONE
        return exactReason(state, view, -1, -1, cutoffExcess(overshoot))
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
        val intTarget = if (boolTarget < 0) payload[0] else -1
        val view = explainingView(state, atLevel, boolTarget, intTarget)
        val linearPayload = if (boolTarget < 0) payload else MIN_SIDE_PAYLOAD
        val integers = explainLinearBound(state, view.coefficients, view.intVars, linearPayload, atTrail, atLevel,
            excludeIdx = view.intSlotOf(intTarget))
        if (integerOnly) return integers
        val out = IntArrayList()
        integers?.let { for (literal in it) out.add(literal) }
        val excess = if (boolTarget < 0) 0L else readCutoffExcess(payload, 1)
        view.terms.premises(state, atTrail, atLevel, view.boolSlotOf(boolTarget), excess, out)
        return out.toIntArray()
    }

    // A deduction above the binding top came after every fixed term was fixed, so the residual explains it; one at or
    // below the top, or on a term the residual folded, takes the row.
    private fun explainingView(state: PropagationState, atLevel: Int, boolTarget: Int, intTarget: Int): CutoffRowTerms {
        val view = residual ?: return row
        return when {
            atLevel <= state.bindingTop -> row
            boolTarget >= 0 && boolSlot[boolTarget] < 0 -> row
            intTarget >= 0 && intSlot[intTarget] < 0 -> row
            else -> view
        }
    }

    // A reason built now: every term set at the current decision level stays cited.
    private fun boolPremises(
        state: PropagationState,
        view: CutoffRowTerms,
        excluded: Int,
        excess: Long,
        out: IntArrayList,
    ): Long = view.terms.premises(state, -1, state.levelToDecisionVar.size, excluded, excess, out)

    // Propagation polls cancellation per term; a conflict reason, built during analysis, only counts work.
    private fun boolMinimum(state: PropagationState, view: CutoffRowTerms, polled: Boolean): Long {
        val vars = view.terms.vars
        val weights = view.terms.weights
        var total = 0L
        for (k in vars.indices) {
            if (polled) state.checkFiniteWork() else state.work++
            val w = weights[k]
            total += when (state.boolValues[vars[k]]) {
                true -> w
                false -> 0L
                null -> if (w < 0L) w else 0L
            }
        }
        return total
    }

    private fun propagateIntActivity(
        state: PropagationState,
        factorId: Int,
        view: CutoffRowTerms,
        activity: CutoffIntActivity,
        upper: Long,
    ): Boolean {
        if (!activity.synced) activity.sync()
        if (activity.minimum > upper) return false
        if (activity.slackCovers(upper)) return true
        val slack = upper - activity.minimum
        val rootFact = state.currentLevel == 0
        val lazy = state.undoLogging && factorId >= 0
        val vars = view.intVars
        val coeffs = view.coefficients
        val byWidth = activity.byWidth
        val widths = activity.widths
        var prefix = activity.fixedPrefix.value
        var next = prefix
        while (next < byWidth.size) {
            if (widths[next] <= slack) break
            state.checkFiniteWork()
            val j = byWidth[next]
            val v = vars[j]
            val d = state.intDomains[v]
            val span = d.max - d.min
            if (span == 0L) {
                if (next == prefix) prefix++
                next++
                continue
            }
            val c = coeffs[j]
            val absC = if (c < 0L) -c else c
            val step = if (absC == 1L) slack else slack / absC
            if (step < span) {
                val lift = if (absC == 1L) 0L else absC - 1L - slack % absC
                val reason = when {
                    rootFact -> null
                    lazy -> linearLazyReason(
                        state, factorId, view.intTermOf(j), useLo = true, slack = lift, extraLit = 0,
                        includeExtraLit = false,
                    )
                    else -> collectLinearLiftedAntecedents(
                        state, coeffs, vars, useLo = true, slack = lift, excludeIdx = j, extraLit = 0,
                        includeExtraLit = false,
                    )
                }
                if (c > 0L) {
                    if (!state.tightenIntMax(v, d.min + step, reason)) return false
                } else {
                    if (!state.tightenIntMin(v, d.max - step, reason)) return false
                }
                if (state.intDomains[v].min == state.intDomains[v].max && next == prefix) prefix++
            }
            next++
        }
        if (prefix > activity.fixedPrefix.value) activity.fixedPrefix.set(prefix)
        return true
    }

    private fun propagateMixed(state: PropagationState, factorId: Int, view: CutoffRowTerms): Boolean {
        val upper = view.compactBound - boolMinimum(state, view, polled = true)
        val activity = view.intActivity
        val slack = if (activity != null) {
            if (!propagateIntActivity(state, factorId, view, activity, upper)) return false
            subExactOrNull(upper, activity.minimum) ?: return true
        } else {
            if (!propagateLinearInterval(state, view.coefficients, view.intVars, 0L, upper, hasLower = false,
                    hasUpper = true, factorId = factorId, termIndex = view.intTerm)
            ) return false
            // Tightening reads the other side of each term, so the integer minimum is the one the pass started from. A
            // minimum past 64 bits skips the Boolean pass, as the Linear helper skips its tightenings; it re-runs once
            // the domains narrow.
            integerMinimum(state, view)?.let { subExactOrNull(upper, it) } ?: return true
        }
        val rootFact = state.currentLevel == 0
        val vars = view.terms.vars
        val weights = view.terms.weights
        val order = view.terms.byWeight
        for (i in order.indices) {
            val k = order[i]
            val w = weights[k]
            val magnitude = if (w < 0L) -w else w
            if (magnitude <= slack) break
            state.checkFiniteWork()
            val v = vars[k]
            if (state.boolValues[v] != null) continue
            val reason = if (rootFact) null else state.lazyReasonSlots(BOOL_TARGET_PAYLOAD, factorId).also {
                it[LAZY_PAYLOAD] = view.boolTermOf(k)
                writeCutoffExcess(it, LAZY_PAYLOAD + 1, magnitude - slack - 1)
            }
            if (!state.pinBool(v, w < 0L, reason)) return false
        }
        return true
    }

    private fun integerMinimum(state: PropagationState, view: CutoffRowTerms): Long? {
        var total = 0L
        for (j in view.intVars.indices) {
            state.work++
            val d = state.intDomains[view.intVars[j]]
            val c = view.coefficients[j]
            val term = mulExactOrNull(c, if (c > 0L) d.min else d.max) ?: return null
            total = addExactOrNull(total, term) ?: return null
        }
        return total
    }

    // As the Linear factor's `≤` reason, over the integer terms, beside the Boolean terms off their minimizing value.
    // The Boolean terms left uncited spend part of the overshoot; the integer terms lift only by what remains.
    private fun mixedConflictReason(state: PropagationState, view: CutoffRowTerms): IntArray {
        val out = IntArrayList()
        val coefficients = view.coefficients
        val intVars = view.intVars
        val upper = view.compactBound - boolMinimum(state, view, polled = false)
        val range = linearSumRange(state, coefficients, intVars)
        val unbounded = range[0] == Long.MIN_VALUE && range[1] == Long.MAX_VALUE
        val overshoot = if (unbounded) -1L else range[0] - upper - 1
        val slack = overshoot - boolPremises(state, view, -1, if (overshoot < 0) 0L else overshoot, out)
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
    private fun propagateExact(state: PropagationState, view: CutoffRowTerms): Boolean {
        val limit = view.bound
        val minimum = exactMinimum(state, view, polled = true)
        if (minimum > limit) return false
        val slack = limit - minimum
        val rootFact = state.currentLevel == 0
        for (j in view.intVars.indices) {
            state.checkFiniteWork()
            val v = view.intVars[j]
            val d = state.intDomains[v]
            val c = view.coefficients[j]
            val step = slack / view.wideCoefficients[j].abs()
            if (c > 0L) {
                val next = bigIntOf(d.min) + step
                if (!next.fitsLong() || next.toLongExact() >= d.max) continue
                val reason = if (rootFact) null else exactReason(state, view, j, -1, 0L)
                if (!state.tightenIntMax(v, next.toLongExact(), reason)) return false
            } else {
                val next = bigIntOf(d.max) - step
                if (!next.fitsLong() || next.toLongExact() <= d.min) continue
                val reason = if (rootFact) null else exactReason(state, view, j, -1, 0L)
                if (!state.tightenIntMin(v, next.toLongExact(), reason)) return false
            }
        }
        val vars = view.terms.vars
        val weights = view.terms.weights
        for (k in vars.indices) {
            state.checkFiniteWork()
            val v = vars[k]
            val magnitude = bigIntOf(weights[k]).abs()
            if (state.boolValues[v] != null || magnitude <= slack) continue
            val reason = if (rootFact) {
                null
            } else {
                exactReason(state, view, -1, k, cutoffExcess(magnitude - slack - BIG_ONE))
            }
            if (!state.pinBool(v, weights[k] < 0L, reason)) return false
        }
        return true
    }

    // Propagation polls cancellation per term; a conflict reason, built during analysis, only counts work.
    private fun exactMinimum(state: PropagationState, view: CutoffRowTerms, polled: Boolean): BigInt {
        val vars = view.terms.vars
        val weights = view.terms.weights
        var minimum = BIG_ZERO
        for (k in vars.indices) {
            if (polled) state.checkFiniteWork() else state.work++
            val w = weights[k]
            when (state.boolValues[vars[k]]) {
                true -> minimum += bigIntOf(w)
                false -> Unit
                null -> if (w < 0L) minimum += bigIntOf(w)
            }
        }
        for (j in view.intVars.indices) {
            if (polled) state.checkFiniteWork() else state.work++
            val d = state.intDomains[view.intVars[j]]
            val c = view.coefficients[j]
            minimum += view.wideCoefficients[j] * bigIntOf(if (c > 0L) d.min else d.max)
        }
        return minimum
    }

    // The integer terms stay cited at their least-activity bounds, so only Boolean terms spend [excess].
    private fun exactReason(
        state: PropagationState,
        view: CutoffRowTerms,
        excludedInt: Int,
        excludedBool: Int,
        excess: Long,
    ): IntArray {
        val out = IntArrayList()
        boolPremises(state, view, excludedBool, excess, out)
        wideSideReason(state, view.intVars, view.wideCoefficients, useLo = true, excludeIdx = excludedInt,
            auxLit = null)?.let { for (literal in it) out.add(literal) }
        return out.toIntArray()
    }

    private companion object {
        // The term, then the high and low words of the overshoot its reason may leave uncited.
        const val BOOL_TARGET_PAYLOAD = 3

        // Every integer term's least-activity bound, as it stood, with no term excluded and no lifting.
        val MIN_SIDE_PAYLOAD = intArrayOf(-1, 1, 0, 0, 0, 0)

        // Object header and the reference and scalar fields beside the arrays it owns.
        const val ROW_FIELD_BYTES = 96L
    }
}

// The terms a cutoff row visits and the bound they answer to: the whole row, or a binding's residual over the terms it
// left free, whose bound is the row's less the activity of the terms it fixed. A residual term's row index is
// `boolTerm(k)` or `intTerm(j)`, and `boolSlot`/`intSlot` invert them, so a reason payload names row terms whichever
// view writes or reads it.
private class CutoffRowTerms(
    val terms: CutoffBoolTerms,
    val intVars: IntArray,
    val coefficients: LongArray,
    private val fixedActivity: BigInt = BIG_ZERO,
    private val boolTerm: IntArray? = null,
    val intTerm: IntArray? = null,
    private val boolSlot: IntArray? = null,
    private val intSlot: IntArray? = null,
) {
    private var wide: Array<BigInt>? = null
    val wideCoefficients: Array<BigInt>
        get() = wide ?: Array(coefficients.size) { bigIntOf(coefficients[it]) }.also { wide = it }
    private val weightMagnitude: BigInt = terms.weights.fold(BIG_ZERO) { total, w -> total + bigIntOf(w).abs() }

    var bound: BigInt = BIG_ZERO
        private set

    // An integer-only row delegates to the Linear factor's propagator at the width the bound needs.
    var linear: LinearPropagator? = null
        private set

    // Trailed incremental least activity over word-safe integer terms, with descending baseline width order.
    var intActivity: CutoffIntActivity? = null
        private set

    // True when an integer-only row's bound fits in signed 64 bits (`compactBound`).
    var compactIntBound = false
        private set

    // A mixed row runs in words while `|bound| + Σ |weights|` fits, so the Boolean share of the activity and the
    // integer terms' bound never overflow; otherwise it runs in exact arithmetic.
    var compact = false
        private set
    var compactBound = 0L
        private set

    fun initActivity(state: PropagationState, baseline: (Int) -> IntDomain, initialSynced: Boolean) {
        intActivity = CutoffIntActivity.createOrNull(state, coefficients, intVars, baseline, initialSynced)
    }

    fun hold(rowBound: BigInt, integerOnly: Boolean) {
        val next = rowBound - fixedActivity
        bound = next
        if (integerOnly) {
            compactIntBound = next.fitsLong()
            if (compactIntBound) {
                compactBound = next.toLongExact()
                linear = LinearPropagator(emptyIntArray(), intVars, coefficients, intVars, LinearOp.LE, compactBound,
                    intTerm)
            } else {
                linear = LinearPropagator(intVars, intVars, wideCoefficients, LinearOp.LE, next)
            }
        } else {
            compact = (next.abs() + weightMagnitude).fitsLong()
            if (compact) compactBound = next.toLongExact()
        }
    }

    // The term arrays, the slot maps a residual shares with its row, the exact operands and the delegate.
    fun sharingMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.owned(this, VIEW_FIELD_BYTES, protected)
        ints(sample, terms.vars, protected)
        longs(sample, terms.weights, protected)
        ints(sample, terms.byWeight, protected)
        ints(sample, intVars, protected)
        longs(sample, coefficients, protected)
        boolTerm?.let { ints(sample, it, protected) }
        intTerm?.let { ints(sample, it, protected) }
        boolSlot?.let { ints(sample, it, protected) }
        intSlot?.let { ints(sample, it, protected) }
        exact(sample, fixedActivity, protected)
        exact(sample, bound, protected)
        wide?.let { exacts(sample, it, protected) }
        intActivity?.sharingMemory(sample, protected)
        linear?.let { delegate ->
            sample.owned(delegate, VIEW_FIELD_BYTES, protected)
            ints(sample, delegate.boolVars, protected)
            ints(sample, delegate.intVars, protected)
            ints(sample, delegate.vars, protected)
            ints(sample, delegate.initialIntEventWatches, protected)
            if (!delegate.isWide) longs(sample, delegate.coeffs, protected)
            delegate.wideCoeffsOrNull?.let { exacts(sample, it, protected) }
            exact(sample, delegate.exactBound, protected)
        }
    }

    fun boolTermOf(k: Int): Int = boolTerm?.get(k) ?: k

    fun intTermOf(j: Int): Int = intTerm?.get(j) ?: j

    fun boolSlotOf(term: Int): Int = if (term < 0) term else boolSlot?.get(term) ?: term

    fun intSlotOf(term: Int): Int = if (term < 0) term else intSlot?.get(term) ?: term
}

// Trailed incremental least activity Σ c(j)·b(j) of a word-safe cutoff view's integer terms, plus their descending
// baseline width order so propagation stops once slack covers the remaining terms and skips any fixed prefix.
private class CutoffIntActivity private constructor(
    private val state: PropagationState,
    private val coeffs: LongArray,
    private val vars: IntArray,
    private val seen: LongArray,
    initialMinimum: Long,
    initialSynced: Boolean,
    val byWidth: IntArray,
    val widths: LongArray,
) : Trailed {
    var minimum = initialMinimum
        private set

    var synced = initialSynced
        private set

    val widest: Long = widths[0]

    val fixedPrefix = RevInt(state, 0)

    private val priorTerm = IntArrayList()
    private val priorBound = LongArrayList()
    private val priorMinimum = LongArrayList()

    fun slackCovers(bound: Long): Boolean {
        val slack = bound - minimum
        return minimum <= bound && (slack >= widest || ((bound xor minimum) and (bound xor slack)) < 0L)
    }

    fun advance(term: Int): Boolean {
        val domain = state.intDomains[vars[term]]
        return move(term, minimizingBound(coeffs[term], domain.min, domain.max))
    }

    fun sync() {
        for (term in vars.indices) {
            state.checkFiniteWork()
            advance(term)
        }
        if (synced) return
        log(SYNC, 0L)
        synced = true
    }

    private fun move(term: Int, bound: Long): Boolean {
        val previous = seen[term]
        if (previous == bound) return false
        log(term, previous)
        seen[term] = bound
        minimum += coeffs[term] * (bound - previous)
        return true
    }

    private fun log(term: Int, bound: Long) {
        if (!state.undoLogging) return
        priorTerm.add(term)
        priorBound.add(bound)
        priorMinimum.add(minimum)
        state.logReversible(this)
    }

    override fun restore() {
        val last = priorTerm.size - 1
        val term = priorTerm[last]
        if (term == SYNC) synced = false else seen[term] = priorBound[last]
        minimum = priorMinimum[last]
        priorTerm.truncateTo(last)
        priorBound.truncateTo(last)
        priorMinimum.truncateTo(last)
    }

    fun sharingMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.owned(this, ACTIVITY_FIELD_BYTES, protected)
        longs(sample, seen, protected)
        ints(sample, byWidth, protected)
        longs(sample, widths, protected)
        ints(sample, priorTerm.borrowBackingArray(), protected)
        longs(sample, priorBound.borrowBackingArray(), protected)
        longs(sample, priorMinimum.borrowBackingArray(), protected)
    }

    companion object {
        private const val SYNC = -1
        private const val ACTIVITY_FIELD_BYTES = 80L

        private fun minimizingBound(coefficient: Long, min: Long, max: Long): Long = if (coefficient > 0L) min else max

        fun createOrNull(
            state: PropagationState,
            coeffs: LongArray,
            vars: IntArray,
            baseline: (Int) -> IntDomain,
            initialSynced: Boolean,
        ): CutoffIntActivity? {
            if (vars.isEmpty()) return null
            val n = vars.size
            val seen = LongArray(n)
            val rawWidths = LongArray(n)
            var sumMin = 0L
            var sumMax = 0L
            var sumWidth = 0L
            state.work += n.toLong()
            for (j in 0 until n) {
                val c = coeffs[j]
                if (c == Long.MIN_VALUE) return null
                val d = baseline(vars[j])
                val span = subExactOrNull(d.max, d.min) ?: return null
                val absC = if (c < 0L) -c else c
                val width = mulExactOrNull(absC, span) ?: return null
                val loProd = mulExactOrNull(c, d.min) ?: return null
                val hiProd = mulExactOrNull(c, d.max) ?: return null
                val minTerm = if (loProd <= hiProd) loProd else hiProd
                val maxTerm = if (loProd <= hiProd) hiProd else loProd
                sumMin = addExactOrNull(sumMin, minTerm) ?: return null
                sumMax = addExactOrNull(sumMax, maxTerm) ?: return null
                sumWidth = addExactOrNull(sumWidth, width) ?: return null
                seen[j] = minimizingBound(c, d.min, d.max)
                rawWidths[j] = width
            }
            val order = argsortBy(n) { a, b -> rawWidths[b].compareTo(rawWidths[a]) }
            val widths = LongArray(n) { rawWidths[order[it]] }
            return CutoffIntActivity(state, coeffs, vars, seen, sumMin, initialSynced, order, widths)
        }
    }
}

// Object header and reference fields of a row view or its delegate, beside the arrays it owns.
private const val VIEW_FIELD_BYTES = 64L

private fun ints(sample: SharingMemoryObservation, value: IntArray, protected: Boolean) =
    sample.owned(value, value.size.toLong() * Int.SIZE_BYTES, protected)

private fun longs(sample: SharingMemoryObservation, value: LongArray, protected: Boolean) =
    sample.owned(value, value.size.toLong() * Long.SIZE_BYTES, protected)

private fun exact(sample: SharingMemoryObservation, value: BigInt, protected: Boolean) =
    sample.owned(value, 32L + (value.magnitudeBitLength().toLong() + 7) / 8, protected)

private fun exacts(sample: SharingMemoryObservation, values: Array<BigInt>, protected: Boolean) {
    sample.ownedReferences(values, values.size.toLong(), protected)
    for (value in values) exact(sample, value, protected)
}
