package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.arithmetic.internals.propagateLinearBounds
import com.eignex.klause.factor.arithmetic.internals.propagateWordSafeLinearUpperBound
import com.eignex.klause.factor.arithmetic.internals.propagateWordSafeLinearUpperBoundFrom
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal class LearnedIntegerPropagator(
    val row: IntegerConflictRow,
    admissionState: PropagationState? = null,
) : LearnedPropagator, IntEventAdvisor {
    // Admission owns this propagator, so its cache owner can unlink it without scanning other rows.
    internal var retentionSlot = -1
    internal var directionRepresentative = false
    internal var directionPrevious: LearnedIntegerPropagator? = null
    internal var directionNext: LearnedIntegerPropagator? = null
    internal var samePrevious: LearnedIntegerPropagator? = null
    internal var sameNext: LearnedIntegerPropagator? = null
    internal var outsidePublicationSubtree = false
    private var fired = false
    override val boolVars: IntArray =
        if (row.guard == Lit.NONE) emptyIntArray() else intArrayOf(Lit.variable(row.guard))
    override val intVars: IntArray = row.variables
    internal val compact: LinearPropagator? = row.compactCoefficients()?.let {
        LinearPropagator(boolVars, intVars, it, intVars, LinearOp.LE, row.bound.toLongExact())
    }
    private val wordSafe = admissionState != null && compact != null &&
        row.wordActivityFits(compact.coeffs, admissionState)
    internal val activity: LearnedRowActivity? = if (!wordSafe) null else {
        LearnedRowActivity(checkNotNull(admissionState), checkNotNull(compact).coeffs, intVars)
    }

    // The conflict test reads only the least activity, and each tightening target only the activity and its term's
    // minimizing bound. The other bound decides just whether a target is new, and lowering it can only make a target
    // redundant, so each term watches the one event that raises its minimum.
    override val initialIntEventWatches: IntArray = IntArray(intVars.size) {
        IntEvent.pack(intVars[it], if (row.coefficients[it] > BIG_ZERO) IntEvent.LB_RAISED else IntEvent.UB_LOWERED)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (outsidePublicationSubtree) return true
        val initial = !fired
        fired = true
        if (!initial) state.integerRowPostInitialFires++
        val workBefore = state.work
        val propagationsBefore = state.propagations
        var consistent = true
        try {
            consistent = propagateRow(state)
            return consistent
        } finally {
            if (!initial && (!consistent || state.propagations != propagationsBefore)) {
                state.integerRowPostInitialUsefulFires++
            }
            state.integerRowPropagationWork += state.work - workBefore
            if (!wordSafe) state.integerRowWidePropagationWork += state.work - workBefore
        }
    }

    private fun propagateRow(state: PropagationState): Boolean {
        if (!state.integerGuardTrueAt(row.guard)) return true
        compact?.let {
            activity?.let { summed ->
                if (summed.synced && summed.slackCovers(it.bound)) return true
                if (!summed.exact) {
                    summed.sync()
                    if (summed.slackCovers(it.bound)) return true
                }
                return propagateWordSafeLinearUpperBoundFrom(state, it.coeffs, intVars, it.bound, summed.minimum,
                    extraLit = row.guard xor 1, includeExtraLit = row.guard != Lit.NONE)
            }
            if (wordSafe) {
                return propagateWordSafeLinearUpperBound(state, it.coeffs, intVars, it.bound,
                    extraLit = row.guard xor 1, includeExtraLit = row.guard != Lit.NONE)
            }
            return propagateLinearBounds(state, it.coeffs, intVars, LinearOp.LE, it.bound,
                extraLit = row.guard xor 1, includeExtraLit = row.guard != Lit.NONE, factorId = -1)
        }
        val minimum = row.minimum(state)
        if (minimum > row.bound) return false
        for (index in intVars.indices) {
            state.checkFiniteWork()
            val variable = intVars[index]
            val coefficient = row.coefficients[index]
            val domain = state.intDomains[variable]
            val lower = coefficient < BIG_ZERO
            state.checkIntegerScalarWork(coefficient, bigIntOf(if (lower) domain.max else domain.min))
            val contribution = coefficient * bigIntOf(if (lower) domain.max else domain.min)
            state.checkIntegerScalarWork(row.bound, minimum)
            val next = IntegerConflictRow.endpoint(row.bound - (minimum - contribution), coefficient)
            if (!next.fitsLong()) continue
            val value = next.toLongExact()
            if (if (lower) value <= domain.min else value >= domain.max) continue
            val reason = explainRow(state, index, state.undo.size)
            if (lower) {
                if (!state.tightenIntMin(variable, value, reason)) return false
            } else if (!state.tightenIntMax(variable, value, reason)) return false
        }
        return true
    }

    // Called with the watched event of term [term] before the row is queued. False only when a fire would change
    // nothing. Every tightening target depends on the activity and the minimizing bounds alone, so an event that
    // moves neither leaves the row where its last fire or a pending one puts it. Slack covering every term width
    // leaves no bound to tighten, and a sum an undo left stale only understates it, so a covered row needs no resum.
    override fun advise(state: PropagationState, term: Int): Boolean {
        val summed = activity ?: return !outsidePublicationSubtree
        if (!summed.synced) return !outsidePublicationSubtree
        state.work++
        state.integerRowPropagationWork++
        val moved = summed.advance(term)
        if (outsidePublicationSubtree || !state.integerGuardTrueAt(row.guard)) return false
        val bound = checkNotNull(compact).bound
        if (summed.slackCovers(bound)) return false
        if (summed.exact) return moved
        summed.refresh()
        state.integerRowPropagationWork += intVars.size
        return !summed.slackCovers(bound)
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray =
        explainRow(state, -1, state.undo.size)

    private fun explainRow(state: PropagationState, excluded: Int, trail: Int): IntArray {
        val literals = ArrayList<Int>()
        if (row.guard != Lit.NONE) literals.add(row.guard xor 1)
        for (index in intVars.indices) {
            state.checkFiniteWork()
            if (index == excluded) continue
            val variable = intVars[index]
            val lower = row.coefficients[index] > BIG_ZERO
            val bound = state.boundAt(variable, lower, trail)
            val root = state.rootDomains[variable]
            if (if (lower) bound <= root.min else bound >= root.max) continue
            val atom = if (lower) state.atomVarGe(variable, bound) else state.atomVarLe(variable, bound)
            literals.add(Lit.make(atom, false))
        }
        return literals.toIntArray()
    }
}
