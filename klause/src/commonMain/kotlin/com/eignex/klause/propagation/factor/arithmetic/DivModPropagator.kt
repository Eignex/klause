package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.DIV_MOD_MAX_CACHED_CELLS
import com.eignex.klause.factor.arithmetic.DIV_MOD_MAX_PAIRS
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.RETAINED_REASON_TERMS
import com.eignex.klause.propagation.ReasonScratch
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal class DivModPropagator(private val relation: DivMod) : Propagator {
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        collectHoleAndBoundAntecedents(state, relation.intVars)

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        // Establishing a historical atom can trigger a nested explanation.
        val scratch = state.divModReasonScratch ?: ReasonScratch()
        state.divModReasonScratch = null
        val out = scratch.literals
        val seen = scratch.resetSeen(maxOf(relation.intVars.size, out.size))
        out.clear()
        for (v in relation.intVars) {
            state.checkFiniteWork()
            val d = state.domainAt(v, atTrail)
            val root = state.rootDomains[v]
            if (d.min > root.min) {
                val lit = Lit.make(state.atomVarGe(v, d.min), false)
                if (seen.add(lit)) out.add(lit)
            }
            if (d.max < root.max) {
                val lit = Lit.make(state.atomVarLe(v, d.max), false)
                if (seen.add(lit)) out.add(lit)
            }
            if (d.holeCount > 0L) {
                val lo = kotlin.math.max(d.min, root.min)
                val hi = kotlin.math.min(d.max, root.max)
                if (lo <= hi) {
                    if (root.spanOrNull(d.holeCount) != null) {
                        var value = root.ceilingOrNull(lo)
                        while (value != null && value <= hi) {
                            state.checkFiniteWork()
                            if (!state.inDomainAt(v, value, atTrail, d)) {
                                val lit = state.exclusionLiteral(v, value, atTrail, d)
                                if (lit != Lit.NONE && seen.add(lit)) out.add(lit)
                            }
                            value = if (value == hi) null else root.higher(value)
                        }
                    } else {
                        d.forEachHoleInRange(lo, hi) { value ->
                            state.checkFiniteWork()
                            if (!state.inDomainAt(v, value, atTrail, d)) {
                                val lit = state.exclusionLiteral(v, value, atTrail, d)
                                if (lit != Lit.NONE && seen.add(lit)) out.add(lit)
                            }
                        }
                    }
                }
            }
        }
        val reason = out.toIntArray()
        if (reason.size <= RETAINED_REASON_TERMS) state.divModReasonScratch = scratch
        return reason
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val hasSlot = factorId in 0 until state.totalFactorCount
        val slot = if (hasSlot) state.refPayload[factorId] as? DivModSlot else null
        val covering = selectCovering(state, slot)
        if (covering != null) return runSupports(state, factorId, hasSlot, slot, covering, null)
        // At level 0, complete tuple support already implies endpoint bounds and builds the retained table once.
        // Above level 0, run the O(1) bounds pass first so newly enumerable operands narrow or refute before scanning.
        if (state.currentLevel == 0 && enumerable(state)) {
            return filterTuples(state, factorId, hasSlot, slot, null)
        }
        var cachedReasonComputed = false
        var cachedReason: IntArray? = null
        fun reason(): IntArray? {
            if (!cachedReasonComputed) {
                cachedReason = when {
                    state.currentLevel == 0 || !state.trackExplanations -> null
                    state.undoLogging && factorId in 0 until state.totalFactorCount ->
                        state.lazyReason(emptyIntArray(), factorId)
                    else -> collectHoleAndBoundAntecedents(state, relation.intVars)
                }
                cachedReasonComputed = true
            }
            return cachedReason
        }
        val divisor = relation.divisor
        if (divisor != null && 0L in state.intDomains[divisor] && !state.excludeIntValue(divisor, 0L, reason())) {
            return false
        }
        val a = state.intDomains[relation.dividend]
        val b = divisor?.let { state.intDomains[it] }
        val constant = relation.constantDivisor ?: b?.takeIf { it.min == it.max }?.min?.let(::bigIntOf)
        val magnitude = constant?.abs() ?: maxOf(bigIntOf(checkNotNull(b).min).abs(), bigIntOf(b.max).abs())
        if (magnitude == BIG_ZERO) return false
        val remainderLimit = magnitude - BIG_ONE
        val nonnegative = relation.convention == DivisionConvention.EUCLIDEAN || a.min >= 0L
        val nonpositive = relation.convention == DivisionConvention.TRUNCATING && a.max <= 0L
        if (!tighten(state, relation.remainder, if (nonnegative) BIG_ZERO else BIG_ZERO - remainderLimit,
                if (nonpositive) BIG_ZERO else remainderLimit, ::reason)) return false
        // Within each nonzero divisor sign, quotient extrema lie at operand interval endpoints.
        val divisors = if (constant != null) listOf(constant) else {
            val domain = checkNotNull(b)
            val endpoints = arrayListOf(domain.min, domain.max)
            if (domain.min <= -1L) endpoints += kotlin.math.min(domain.max, -1L)
            if (domain.max >= 1L) endpoints += kotlin.math.max(domain.min, 1L)
            endpoints.filter { it != 0L }.distinct().map(::bigIntOf)
        }
        val quotients = divisors.flatMap { value ->
            listOf(checkNotNull(relation.outputs(bigIntOf(a.min), value)).first,
                checkNotNull(relation.outputs(bigIntOf(a.max), value)).first)
        }
        // The rounded extrema ignore the remainder's bounds and so keep dividends no quotient completes. Search would
        // refute such a gap one value per conflict.
        val rest = state.intDomains[relation.remainder]
        val lowProduct = bigIntOf(a.min) - bigIntOf(rest.max)
        val highProduct = bigIntOf(a.max) - bigIntOf(rest.min)
        val exactQuotients = divisors.flatMap { value -> listOf(lowProduct to value, highProduct to value) }
        val lowerQ = maxOf(
            quotients.reduce { first, second -> minOf(first, second) },
            exactQuotients.map { (product, value) -> ceilDiv(product, value) }
                .reduce { first, second -> minOf(first, second) },
        )
        val upperQ = minOf(
            quotients.reduce { first, second -> maxOf(first, second) },
            exactQuotients.map { (product, value) -> floorDiv(product, value) }
                .reduce { first, second -> maxOf(first, second) },
        )
        if (!tighten(state, relation.quotient, lowerQ, upperQ, ::reason)) return false
        val q = state.intDomains[relation.quotient]
        val r = state.intDomains[relation.remainder]
        val products = divisors.flatMap { value -> listOf(value * bigIntOf(q.min), value * bigIntOf(q.max)) }
        val lowerProduct = products.reduce { first, second -> minOf(first, second) }
        val upperProduct = products.reduce { first, second -> maxOf(first, second) }
        if (!tighten(state, relation.dividend, lowerProduct + bigIntOf(r.min),
                upperProduct + bigIntOf(r.max), ::reason)) return false
        val currentA = state.intDomains[relation.dividend]
        if (!tighten(state, relation.remainder, bigIntOf(currentA.min) - upperProduct,
                bigIntOf(currentA.max) - lowerProduct, ::reason)) return false
        if (divisor != null && !filterDivisor(state, divisor, ::reason)) return false
        if (state.intDomains[relation.dividend].isFixed && (divisor == null || state.intDomains[divisor].isFixed)) {
            return true
        }
        return !enumerable(state) || filterTuples(state, factorId, hasSlot, slot, cachedReason)
    }

    private fun filterDivisor(state: PropagationState, divisor: Int, reason: () -> IntArray?): Boolean {
        val currentR = state.intDomains[relation.remainder]
        val minimumMagnitude = when {
            currentR.min > 0L -> bigIntOf(currentR.min)
            currentR.max < 0L -> BIG_ZERO - bigIntOf(currentR.max)
            else -> BIG_ZERO
        }
        val currentB = state.intDomains[divisor]
        if (currentB.min > 0L && !tighten(state, divisor, minimumMagnitude + BIG_ONE,
                bigIntOf(currentB.max), reason)) return false
        if (currentB.max < 0L && !tighten(state, divisor, bigIntOf(currentB.min),
                BIG_ZERO - minimumMagnitude - BIG_ONE, reason)) return false
        val currentQ = state.intDomains[relation.quotient]
        if (currentQ.min == currentQ.max && currentQ.min != 0L) {
            val dividend = state.intDomains[relation.dividend]
            val low = bigIntOf(dividend.min) - bigIntOf(currentR.max)
            val high = bigIntOf(dividend.max) - bigIntOf(currentR.min)
            val denominator = bigIntOf(currentQ.min)
            val lower = ceilDiv(if (currentQ.min > 0L) low else high, denominator)
            val upper = floorDiv(if (currentQ.min > 0L) high else low, denominator)
            if (!tighten(state, divisor, lower, upper, reason)) return false
        }
        return true
    }

    private fun enumerable(state: PropagationState): Boolean {
        val dividends = state.intDomains[relation.dividend].spanOrNull(DIV_MOD_MAX_PAIRS.toLong()) ?: return false
        val divisors = relation.divisor?.let {
            state.intDomains[it].spanOrNull(DIV_MOD_MAX_PAIRS.toLong()) ?: return false
        }
        return dividends.size.toLong() * (divisors?.size ?: 1) <= DIV_MOD_MAX_PAIRS
    }

    private fun selectCovering(state: PropagationState, slot: DivModSlot?): DivModSupports? {
        val transient = slot?.pending
        if (transient != null && transient.covers(state)) return transient
        if (transient != null) slot.clearTransient()
        val cached = slot?.cached
        return if (cached != null && cached.covers(state)) cached else null
    }

    private fun filterTuples(
        state: PropagationState,
        factorId: Int,
        hasSlot: Boolean,
        slot: DivModSlot?,
        reason: IntArray?,
    ): Boolean {
        val supports = selectCovering(state, slot) ?: createSupports(state, factorId, hasSlot, slot)
        return runSupports(state, factorId, hasSlot, slot, supports, reason)
    }

    private fun runSupports(
        state: PropagationState,
        factorId: Int,
        hasSlot: Boolean,
        slot: DivModSlot?,
        supports: DivModSupports,
        reason: IntArray?,
    ): Boolean = try {
        val ok = supports.propagate(state, factorId, reason, DIV_MOD_MAX_PAIRS)
        if (!supports.retained) slot?.clearTransient()
        ok
    } catch (stop: FinitePropagationInterrupted) {
        if (hasSlot && !supports.retained) {
            val target = slot ?: DivModSlot().also { state.refPayload[factorId] = it }
            target.parkTransient(state, supports)
        }
        throw stop
    }

    private fun createSupports(
        state: PropagationState,
        factorId: Int,
        hasSlot: Boolean,
        slot: DivModSlot?,
    ): DivModSupports {
        if (state.work >= state.workLimit) throw FinitePropagationInterrupted()
        val cached = slot?.cached
        // Retain Compact-Table indices only at level 0; branch-local tables run as a single-pass transient filter
        // so probes do not churn slot.cached or pay index construction for one-shot narrowed operands.
        val available = if (hasSlot && state.currentLevel == 0) {
            DIV_MOD_MAX_CACHED_CELLS - state.divModSupportCells + (cached?.storageCells ?: 0)
        } else {
            0
        }
        return DivModSupports(relation, state, available).also {
            if (hasSlot && it.retained) {
                val target = slot ?: DivModSlot().also { created -> state.refPayload[factorId] = created }
                target.cached = it
                state.divModSupportCells += it.storageCells - (cached?.storageCells ?: 0)
            }
        }
    }

    private fun tighten(state: PropagationState, variable: Int, lower: BigInt, upper: BigInt,
        reason: () -> IntArray?): Boolean {
        val domain = state.intDomains[variable]
        if (lower > bigIntOf(domain.max) || upper < bigIntOf(domain.min)) return false
        val tightenMin = lower > bigIntOf(domain.min)
        val tightenMax = upper < bigIntOf(domain.max)
        if (!tightenMin && !tightenMax) return true
        val ant = reason()
        if (tightenMin && !state.tightenIntMin(variable, lower.toLongExact(), ant)) return false
        return !tightenMax || state.tightenIntMax(variable, upper.toLongExact(), ant)
    }
}
