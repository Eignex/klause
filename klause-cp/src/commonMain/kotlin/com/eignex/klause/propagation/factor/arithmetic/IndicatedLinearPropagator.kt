package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.internals.integralQuotientOrNull
import com.eignex.klause.factor.arithmetic.internals.predecessorOrNull
import com.eignex.klause.factor.arithmetic.internals.successorOrNull
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.complemented
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factor.arithmetic.internals.CompactBoundsReason
import com.eignex.klause.propagation.factor.arithmetic.internals.PAIR_DISJOINT_PAYLOAD_SIZE
import com.eignex.klause.propagation.factor.arithmetic.internals.PAIR_HOLE_PAYLOAD_SIZE
import com.eignex.klause.propagation.factor.arithmetic.internals.PairEquality
import com.eignex.klause.propagation.factor.arithmetic.internals.SETTLE_FALSE
import com.eignex.klause.propagation.factor.arithmetic.internals.SETTLE_NEEDS_ALL_BOUNDS
import com.eignex.klause.propagation.factor.arithmetic.internals.SETTLE_TRUE
import com.eignex.klause.propagation.factor.arithmetic.internals.SETTLE_UNDECIDED
import com.eignex.klause.propagation.factor.arithmetic.internals.collectLinearLiftedAntecedents
import com.eignex.klause.propagation.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.propagation.factor.arithmetic.internals.explainPairHole
import com.eignex.klause.propagation.factor.arithmetic.internals.linearLazyReason
import com.eignex.klause.propagation.factor.arithmetic.internals.linearSumRange
import com.eignex.klause.propagation.factor.arithmetic.internals.propagateIndicatedCompactLinear
import com.eignex.klause.propagation.factor.arithmetic.internals.unreachableEqualityReason
import com.eignex.klause.propagation.factor.arithmetic.internals.widePropagateIndicated
import com.eignex.klause.propagation.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.propagation.factor.arithmetic.internals.wideSumRange
import com.eignex.klause.propagation.lazyReasonSlots
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExactOrNull

// A row under an indicator literal: `indicatorLit → row`, or `indicatorLit ↔ row` when `equivalent`. Only the
// equivalence infers the indicator from a row that holds and enforces the complement of the row.
@InternalKlauseApi
abstract class IndicatedLinearPropagator(
    private val indicatorLit: Int,
    private val equivalent: Boolean,
    boolVars: IntArray,
    intVars: IntArray,
    body: LinearRowBody,
) : LinearRowPropagator(boolVars, intVars, body) {

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        when (payload.size) {
            PAIR_HOLE_PAYLOAD_SIZE -> explainPairHole(state, payload)
            PAIR_DISJOINT_PAYLOAD_SIZE -> checkNotNull(pairEquality).disjointReasonAt(state, atTrail)
            else -> super.explain(state, factorId, payload, atTrail, atLevel)
        }

    private val indicatorVar: Int = Lit.variable(indicatorLit)
    private val indicatorPositive: Boolean = Lit.isPositive(indicatorLit)
    private val positiveCause: Int = Lit.negate(indicatorLit)
    private val complementOp: LinearOp = op.complemented()
    private val complementBoundOrNull: Long? = when (op) {
        LinearOp.LE -> successorOrNull(compactBound)
        LinearOp.GE -> predecessorOrNull(compactBound)
        else -> compactBound
    }
    private val complementBound: Long = complementBoundOrNull ?: 0L
    private val hasComplementOverflow: Boolean = complementBoundOrNull == null

    // A single term over its target decides the row by membership, even while its interval straddles the target.
    private val decidesByTarget: Boolean =
        vars.size == 1 && (op == LinearOp.EQ || (equivalent && op == LinearOp.NE))
    private val equalityTarget: Long? = when {
        vars.size != 1 || (op != LinearOp.EQ && op != LinearOp.NE) -> null
        compactCoeffs != null -> integralQuotientOrNull(compactBound, compactCoeffs[0])
        else -> integralQuotientOrNull(checkNotNull(wideBound), checkNotNull(wideCoeffsOrNull)[0])
    }
    private val binaryEqualityTarget: Int = equalityTarget?.takeIf { it in 0L..1L }?.toInt() ?: -1

    private val pairClassification: Any? = PairEquality.classify(
        vars, op, equivalent, compactCoeffs, compactBound, wideCoeffsOrNull, wideBound,
    )
    private val pairEquality: PairEquality? = pairClassification as? PairEquality
    private val pairImpossible: Boolean = pairClassification === PairEquality.IMPOSSIBLE

    // An interior hole at the target (1-var) or in either variable of a 2-var equality/offset settles or mirrors
    // the row, so value removals wake the factor too.
    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars).let {
        when {
            decidesByTarget && equalityTarget != null -> it + IntEvent.pack(vars[0], IntEvent.VALUE_REMOVED)
            pairEquality != null ->
                it + IntEvent.pack(vars[0], IntEvent.VALUE_REMOVED) + IntEvent.pack(vars[1], IntEvent.VALUE_REMOVED)
            else -> it
        }
    }

    // What the indicator demands of the row: that it holds, that it fails, or nothing.
    private fun demand(state: PropagationState): Boolean? {
        val value = state.boolValues[indicatorVar] ?: return null
        return (value == Lit.isPositive(indicatorLit)).takeIf { it || equivalent }
    }

    // The indicator literal its assignment makes false, which every deduction under a demand cites.
    private fun indicatorCause(demand: Boolean): Int = if (demand) Lit.negate(indicatorLit) else indicatorLit

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val demand = demand(state)
        val cause = demand?.let { indicatorCause(it) }
        if (decidesByTarget && targetUnreachable(state)) {
            return unreachableEqualityReason(state, vars[0], equalityTarget, cause)
        }
        if (pairImpossible) return cause?.let { intArrayOf(it) }
        val compact = compactCoeffs
        if (demand != null && compact != null) {
            linearSumRange(state, compact, vars) { lo, hi ->
                compactSide(lo, hi, holds = !demand)?.let { useLo ->
                    return collectLinearLiftedAntecedents(
                        state, compact, vars, useLo, compactSlack(lo, hi, useLo, holds = !demand),
                        extraLit = indicatorCause(demand), includeExtraLit = true,
                    )
                }
            }
        } else if (demand != null) {
            val wide = checkNotNull(wideCoeffsOrNull)
            val (sumLo, sumHi) = wideSumRange(state, vars, wide)
            wideSide(sumLo, sumHi, holds = !demand)?.let { return wideSideReason(state, vars, wide, it, -1, cause) }
        }
        val pair = pairEquality
        if (pair != null && (demand == null || demand == (op == LinearOp.EQ))) {
            return pair.disjointReason(state, cause)
        }
        return collectLinearTightenAntecedents(
            state, vars, excludeIdx = -1, extraLit = cause ?: 0, includeExtraLit = cause != null,
        )
    }

    // The orders compare the least and the greatest value of the sum with the bound.
    private fun rowTruth(loOrder: Int, hiOrder: Int): Boolean? {
        val pinned = loOrder == 0 && hiOrder == 0
        val missed = loOrder > 0 || hiOrder < 0
        return when (op) {
            LinearOp.LE -> if (hiOrder <= 0) true else if (loOrder > 0) false else null
            LinearOp.GE -> if (loOrder >= 0) true else if (hiOrder < 0) false else null
            LinearOp.EQ -> if (pinned) true else if (missed) false else null
            LinearOp.NE -> if (missed) true else if (pinned) false else null
        }
    }

    // The end of the sum that alone makes the row hold or fail: true for the lower end, false for the upper, null
    // when it takes both.
    private fun settlingSide(loOrder: Int, hiOrder: Int, holds: Boolean): Boolean? = when (op) {
        LinearOp.LE -> if (holds) false.takeIf { hiOrder <= 0 } else true.takeIf { loOrder > 0 }
        LinearOp.GE -> if (holds) true.takeIf { loOrder >= 0 } else false.takeIf { hiOrder < 0 }
        LinearOp.EQ, LinearOp.NE -> when {
            holds == (op == LinearOp.EQ) -> null
            loOrder > 0 -> true
            hiOrder < 0 -> false
            else -> null
        }
    }

    private fun compactSide(lo: Long, hi: Long, holds: Boolean): Boolean? =
        if (lo == Long.MIN_VALUE && hi == Long.MAX_VALUE) null // an overflowed range settles nothing
        else settlingSide(lo.compareTo(compactBound), hi.compareTo(compactBound), holds)

    private fun wideSide(sumLo: BigInt, sumHi: BigInt, holds: Boolean): Boolean? {
        val bound = checkNotNull(wideBound)
        return settlingSide(sumLo.compareTo(bound), sumHi.compareTo(bound), holds)
    }

    // How far the settling end may move back and still settle the row; an overflowed gap grants nothing.
    private fun compactSlack(lo: Long, hi: Long, useLo: Boolean, holds: Boolean): Long {
        val gap = (if (useLo) subExactOrNull(lo, compactBound) else subExactOrNull(compactBound, hi))
            ?: return 0L
        val reachesBound = holds && (op == LinearOp.LE || op == LinearOp.GE)
        return if (reachesBound) gap else gap - 1L
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val value = state.boolValues[indicatorVar]
        val demandCode = when {
            value == null -> DEMAND_NONE
            value == indicatorPositive -> DEMAND_HOLDS
            equivalent -> DEMAND_FAILS
            else -> return true
        }
        pairEquality?.let { pair ->
            if (demandCode == DEMAND_NONE) {
                val dx = state.intDomains[pair.x]
                val dy = state.intDomains[pair.y]
                if ((dx.min != dx.max || dy.min != dy.max) && pair.hasWitnessFast(state, factorId, dx, dy)) return true
            } else if ((demandCode == DEMAND_HOLDS) != (op == LinearOp.EQ)) {
                val dx = state.intDomains[pair.x]
                val dy = state.intDomains[pair.y]
                if (dx.min != dx.max && dy.min != dy.max) return true
            } else if (pair.isSynced(state, factorId)) {
                return true
            }
        }
        val compact = compactCoeffs
        return if (compact != null) {
            propagateCompact(state, factorId, compact, demandCode)
        } else {
            propagateWide(state, factorId)
        }
    }

    // Records that the row holds or fails on its own; null when an implied row holds, which says nothing.
    private inline fun settle(state: PropagationState, holds: Boolean, reason: () -> IntArray?): Boolean? {
        if (!equivalent && holds) return null
        val indicator = holds == Lit.isPositive(indicatorLit)
        val current = state.boolValues[indicatorVar]
        if (current != null) {
            if (!equivalent || current == indicator) return current == indicator
            return state.pinBool(indicatorVar, indicator, null)
        }
        return state.pinBool(indicatorVar, indicator, reason())
    }

    private fun settleByTarget(state: PropagationState): Boolean? =
        if (decidesByTarget && targetUnreachable(state)) {
            settle(state, holds = op == LinearOp.NE) { unreachableEqualityReason(state, vars[0], equalityTarget) }
        } else {
            null
        }

    private fun settlePair(state: PropagationState, factorId: Int): Boolean? =
        if (pairEquality != null && demand(state) == null && !pairEquality.hasWitness(state, factorId)) {
            settle(state, holds = op == LinearOp.NE) {
                when {
                    state.currentLevel == 0 -> null
                    state.undoLogging && factorId >= 0 -> state.lazyReasonSlots(PAIR_DISJOINT_PAYLOAD_SIZE, factorId)
                    else -> pairEquality.disjointReason(state, null)
                }
            }
        } else {
            null
        }

    private fun propagateCompact(
        state: PropagationState,
        factorId: Int,
        compact: LongArray,
        demandCode: Int,
    ): Boolean {
        if (binaryEqualityTarget >= 0) propagateBinaryEquality(state, binaryEqualityTarget.toLong())?.let { return it }
        if (pairImpossible) settle(state, holds = op == LinearOp.NE) { null }?.let { return it }
        val effectiveOp = when (demandCode) {
            DEMAND_HOLDS -> op
            DEMAND_FAILS -> complementOp
            else -> null
        }
        val effectiveBound = if (demandCode == DEMAND_FAILS) complementBound else compactBound
        val complementOverflow = demandCode == DEMAND_FAILS && hasComplementOverflow
        val cause = when (demandCode) {
            DEMAND_HOLDS -> positiveCause
            DEMAND_FAILS -> indicatorLit
            else -> 0
        }
        if (!propagateIndicatedCompactLinear(
                state = state,
                coeffs = compact,
                vars = vars,
                factorId = factorId,
                resumable = pairEquality == null,
                indicator = this,
                effectiveOp = effectiveOp,
                effectiveBound = effectiveBound,
                complementOverflow = complementOverflow,
                cause = cause,
            )
        ) {
            return false
        }
        if (pairEquality != null && effectiveOp == LinearOp.EQ) {
            return pairEquality.mirrorHoles(state, factorId, cause)
        }
        return true
    }

    @Suppress("LongParameterList")
    internal fun settleCompact(
        state: PropagationState,
        factorId: Int,
        compact: LongArray,
        hasRange: Boolean,
        sumLo: Long,
        sumHi: Long,
        scan: CompactBoundsReason?,
    ): Int {
        if (hasRange) {
            val settled = settleRange(state, factorId, compact, sumLo, sumHi, scan)
            if (settled != SETTLE_UNDECIDED) return settled
        }
        if (decidesByTarget) {
            settleByTarget(state)?.let { return if (it) SETTLE_TRUE else SETTLE_FALSE }
        }
        if (pairEquality != null) {
            settlePair(state, factorId)?.let { return if (it) SETTLE_TRUE else SETTLE_FALSE }
        }
        return SETTLE_UNDECIDED
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun settleRange(
        state: PropagationState,
        factorId: Int,
        compact: LongArray,
        lo: Long,
        hi: Long,
        scan: CompactBoundsReason?,
    ): Int {
        val holds = rowTruth(lo.compareTo(compactBound), hi.compareTo(compactBound)) ?: return SETTLE_UNDECIDED
        if (!equivalent && holds) return SETTLE_UNDECIDED
        val indicator = holds == indicatorPositive
        val current = state.boolValues[indicatorVar]
        if (current != null) {
            val ok = if (!equivalent || current == indicator) current == indicator
            else state.pinBool(indicatorVar, indicator, null)
            return if (ok) SETTLE_TRUE else SETTLE_FALSE
        }
        val side = compactSide(lo, hi, holds)
        val reason = if (side != null) {
            val slack = compactSlack(lo, hi, side, holds)
            when {
                state.undoLogging && factorId >= 0 ->
                    linearLazyReason(state, factorId, -1, side, slack, 0, false)
                state.currentLevel == 0 -> null
                else -> collectLinearLiftedAntecedents(state, compact, vars, side, slack)
            }
        } else if (state.currentLevel == 0 && !state.undoLogging) {
            null
        } else if (scan != null) {
            scan.collectAllBoundsReason(state, vars)
        } else {
            return SETTLE_NEEDS_ALL_BOUNDS
        }
        return if (state.pinBool(indicatorVar, indicator, reason)) SETTLE_TRUE else SETTLE_FALSE
    }

    private fun propagateWide(state: PropagationState, factorId: Int): Boolean {
        if (pairImpossible) settle(state, holds = op == LinearOp.NE) { null }?.let { return it }
        val wide = checkNotNull(wideCoeffsOrNull)
        val exact = checkNotNull(wideBound)
        val demand = demand(state)
        val effectiveOp = demand?.let { if (it) op else op.complemented() }
        val bound = when {
            demand == null || demand -> exact
            op == LinearOp.LE -> exact + BIG_ONE
            op == LinearOp.GE -> exact - BIG_ONE
            else -> exact
        }
        val cause = demand?.let(::indicatorCause) ?: 0
        if (!widePropagateIndicated(
                state = state,
                vars = vars,
                coeffs = wide,
                factorId = factorId,
                resumable = pairEquality == null,
                onRange = { sumLo, sumHi, settleReason ->
                    rowTruth(sumLo.compareTo(exact), sumHi.compareTo(exact))?.let { holds ->
                        settle(state, holds) { settleReason(wideSide(sumLo, sumHi, holds)) }
                    }
                },
                onUnsettled = { settleByTarget(state) ?: settlePair(state, factorId) },
                effectiveOp = effectiveOp,
                effectiveBound = bound,
                cause = cause,
            )
        ) {
            return false
        }
        if (pairEquality != null && effectiveOp == LinearOp.EQ) {
            return pairEquality.mirrorHoles(state, factorId, cause)
        }
        return true
    }

    private fun propagateBinaryEquality(state: PropagationState, target: Long): Boolean? {
        val variable = vars[0]
        val root = state.rootDomains[variable]
        if (root.min < 0L || root.max > 1L) return null
        state.work++
        val domain = state.intDomains[variable]
        if (domain.min == domain.max) {
            val holds = (domain.min == target) == (op == LinearOp.EQ)
            return settle(state, holds) { state.composeIntVarAtomAntecedents(vars) } ?: true
        }
        val demand = demand(state) ?: return true
        val value = if (demand == (op == LinearOp.EQ)) target else 1L - target
        val reason = intArrayOf(indicatorCause(demand))
        return if (value == 1L) state.tightenIntMin(variable, value, reason) else {
            state.tightenIntMax(variable, value, reason)
        }
    }

    private fun targetUnreachable(state: PropagationState): Boolean {
        val compact = compactCoeffs
        if (compact != null) {
            if (compact[0] == 0L) return compactBound != 0L
        } else if (checkNotNull(wideCoeffsOrNull)[0] == BIG_ZERO) {
            return checkNotNull(wideBound) != BIG_ZERO
        }
        val value = equalityTarget ?: return true
        return value !in state.intDomains[vars[0]]
    }

    private companion object {
        const val DEMAND_FAILS = -1
        const val DEMAND_NONE = 0
        const val DEMAND_HOLDS = 1
    }
}
