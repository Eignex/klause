package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.arithmetic.internals.propagateLinearBounds
import com.eignex.klause.factor.arithmetic.internals.propagateWordSafeLinearUpperBound
import com.eignex.klause.factor.arithmetic.internals.propagateWordSafeLinearUpperBoundFrom
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.subExactOrNull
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
    internal val boolTermCount: Int = run {
        var count = 0
        while (count < row.variables.size && isBoolRowVar(row.variables[count])) count++
        count
    }
    override val boolVars: IntArray = buildBoolVars(row, boolTermCount)
    override val intVars: IntArray = if (boolTermCount == 0) {
        row.variables
    } else {
        IntArray(row.variables.size - boolTermCount) { row.variables[boolTermCount + it] }
    }
    internal val compact: LinearPropagator? = if (boolTermCount == 0) {
        row.compactCoefficients()?.let {
            LinearPropagator(boolVars, intVars, it, intVars, LinearOp.LE, row.bound.toLongExact())
        }
    } else {
        null
    }
    internal val compactCoeffs: LongArray? = compact?.coeffs ?: row.compactCoefficients()
    private val compactBound: Long = if (compactCoeffs != null) row.bound.toLongExact() else 0L
    private val wordSafe = admissionState != null && compactCoeffs != null &&
        row.wordActivityFits(compactCoeffs, admissionState)
    internal val activity: MinimumRowActivity? = if (!wordSafe) null else {
        MinimumRowActivity.overRoot(checkNotNull(admissionState), checkNotNull(compactCoeffs), row.variables)
    }

    // Falsified literal that raises a Boolean term's least activity: `¬b` for `+c·b` (b=true) and `b` for `-c·b`.
    internal val boolEventWatches: IntArray = if (boolTermCount == 0) {
        emptyIntArray()
    } else {
        IntArray(boolTermCount) { Lit.make(rowBoolVar(row.variables[it]), row.coefficients[it] < BIG_ZERO) }
    }

    // The conflict test reads only the least activity, and each tightening target only the activity and its term's
    // minimizing bound. The other bound decides just whether a target is new, and lowering it can only make a target
    // redundant, so each term watches the one event that raises its minimum.
    override val initialIntEventWatches: IntArray = if (intVars.isEmpty()) {
        emptyIntArray()
    } else {
        IntArray(intVars.size) {
            IntEvent.pack(
                intVars[it],
                if (row.coefficients[boolTermCount + it] > BIG_ZERO) IntEvent.LB_RAISED else IntEvent.UB_LOWERED,
            )
        }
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
                state.arithmeticLearningTrace?.laterUse(factorId, state.currentLevel)
            }
            state.integerRowPropagationWork += state.work - workBefore
            if (!wordSafe) state.integerRowWidePropagationWork += state.work - workBefore
        }
    }

    private fun propagateRow(state: PropagationState): Boolean {
        if (!state.integerGuardTrueAt(row.guard)) return true
        if (boolTermCount == 0) {
            compact?.let {
                activity?.let { summed ->
                    if (!summed.synced) summed.sync()
                    if (summed.slackCovers(it.bound)) return true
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
        } else {
            val coeffs = compactCoeffs
            val summed = activity
            if (coeffs != null && summed != null) {
                return propagateWordMixed(state, coeffs, summed)
            }
        }
        val minimum = row.minimum(state)
        if (minimum > row.bound) return false
        for (index in row.variables.indices) {
            state.checkFiniteWork()
            val variable = row.variables[index]
            val coefficient = row.coefficients[index]
            val domain = state.rowDomain(variable)
            val lower = coefficient < BIG_ZERO
            state.checkIntegerScalarWork(coefficient, bigIntOf(if (lower) domain.max else domain.min))
            val contribution = coefficient * bigIntOf(if (lower) domain.max else domain.min)
            state.checkIntegerScalarWork(row.bound, minimum)
            val next = IntegerConflictRow.endpoint(row.bound - (minimum - contribution), coefficient)
            if (!next.fitsLong()) continue
            val value = next.toLongExact()
            if (if (lower) value <= domain.min else value >= domain.max) continue
            val reason = explainRow(state, index, state.undo.size)
            if (isBoolRowVar(variable)) {
                val boolVar = rowBoolVar(variable)
                if (lower) {
                    if (value >= 1L && !state.pinBool(boolVar, true, reason)) return false
                } else if (value <= 0L && !state.pinBool(boolVar, false, reason)) return false
            } else if (lower) {
                if (!state.tightenIntMin(variable, value, reason)) return false
            } else if (!state.tightenIntMax(variable, value, reason)) return false
        }
        return true
    }

    private fun propagateWordMixed(
        state: PropagationState,
        coeffs: LongArray,
        summed: MinimumRowActivity,
    ): Boolean {
        if (!summed.synced) summed.sync()
        if (summed.slackCovers(compactBound)) return true
        val minimum = summed.minimum
        if (minimum > compactBound) return false
        val slack = compactBound - minimum
        val rootFact = state.currentLevel == 0
        for (index in 0 until boolTermCount) {
            state.work++
            if ((index and 63) == 0) state.finiteWork.check()
            val c = coeffs[index]
            val mag = if (c < 0L) -c else c
            if (mag <= slack) continue
            val boolVar = rowBoolVar(row.variables[index])
            if (state.boolAssignedAt(boolVar)) continue
            val reason = if (rootFact) null else explainWordRow(state, coeffs, index, mag - slack - 1L)
            if (!state.pinBool(boolVar, c < 0L, reason)) return false
        }
        for (index in boolTermCount until row.variables.size) {
            state.work++
            if ((index and 63) == 0) state.finiteWork.check()
            val v = row.variables[index]
            val d = state.intDomains[v]
            val span = d.max - d.min
            if (span == 0L) continue
            val c = coeffs[index]
            val absC = if (c < 0L) -c else c
            val step = if (absC == 1L) slack else slack / absC
            if (step >= span) continue
            val lift = if (absC == 1L) 0L else absC - 1L - slack % absC
            val reason = if (rootFact) null else explainWordRow(state, coeffs, index, lift)
            if (c > 0L) {
                if (!state.tightenIntMax(v, d.min + step, reason)) return false
            } else {
                if (!state.tightenIntMin(v, d.max - step, reason)) return false
            }
        }
        return true
    }

    // Called with the watched event of term [term] before the row is queued. False only when a fire would change
    // nothing. Every tightening target depends on the activity and the minimizing bounds alone, so an event that
    // moves neither leaves the row where its last fire or a pending one puts it. Once synced the activity is exact,
    // and slack covering every term width leaves no bound to tighten.
    override fun advise(state: PropagationState, term: Int): Boolean {
        val summed = activity ?: return !outsidePublicationSubtree
        if (!summed.synced) return !outsidePublicationSubtree
        state.work++
        state.integerRowPropagationWork++
        if (!summed.advance(term)) return false
        if (outsidePublicationSubtree || !state.integerGuardTrueAt(row.guard)) return false
        return !summed.slackCovers(compactBound)
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray {
        val coeffs = compactCoeffs
        val summed = activity
        if (boolTermCount > 0 && coeffs != null && summed != null && summed.synced) {
            val overshoot = subExactOrNull(summed.minimum, compactBound)?.let { if (it > 0L) it - 1L else 0L } ?: 0L
            return explainWordRow(state, coeffs, excluded = -1, overshoot = overshoot)
        }
        return explainRow(state, -1, state.undo.size)
    }

    private fun explainWordRow(
        state: PropagationState,
        coeffs: LongArray,
        excluded: Int,
        overshoot: Long,
    ): IntArray {
        val literals = IntArrayList()
        if (row.guard != Lit.NONE) literals.add(row.guard xor 1)
        val atLevel = if (excluded >= 0) state.currentLevel else state.levelToDecisionVar.size
        var remaining = overshoot
        for (index in 0 until boolTermCount) {
            state.work++
            if ((index and 63) == 0) state.finiteWork.check()
            if (index == excluded) continue
            val boolVar = rowBoolVar(row.variables[index])
            val c = coeffs[index]
            val lower = c > 0L
            if (!state.boolAssignedAt(boolVar) || state.boolValueAt(boolVar) != lower) continue
            val level = state.booleanReasons.levelAt(boolVar)
            if (level == 0) continue
            val lit = Lit.make(boolVar, !lower)
            if (row.guard != Lit.NONE && lit == (row.guard xor 1)) continue
            val mag = if (c < 0L) -c else c
            if (level < atLevel && mag in 0L..remaining) {
                remaining -= mag
                continue
            }
            literals.add(lit)
        }
        val trail = state.undo.size
        for (index in boolTermCount until row.variables.size) {
            state.work++
            if ((index and 63) == 0) state.finiteWork.check()
            if (index == excluded) continue
            val variable = row.variables[index]
            val lower = coeffs[index] > 0L
            val bound = state.boundAt(variable, lower, trail)
            val root = state.rootDomains[variable]
            if (if (lower) bound <= root.min else bound >= root.max) continue
            val atom = if (lower) state.atomVarGe(variable, bound) else state.atomVarLe(variable, bound)
            literals.add(Lit.make(atom, false))
        }
        return literals.toIntArray()
    }

    private fun explainRow(state: PropagationState, excluded: Int, trail: Int): IntArray {
        val literals = ArrayList<Int>()
        if (row.guard != Lit.NONE) literals.add(row.guard xor 1)
        for (index in row.variables.indices) {
            state.checkFiniteWork()
            if (index == excluded) continue
            val variable = row.variables[index]
            val lower = row.coefficients[index] > BIG_ZERO
            if (isBoolRowVar(variable)) {
                val boolVar = rowBoolVar(variable)
                if (!state.boolAssignedAt(boolVar) || state.boolValueAt(boolVar) != lower) continue
                if (state.booleanReasons.levelAt(boolVar) == 0) continue
                if (!state.boolPinnedAt(boolVar, trail)) continue
                val lit = Lit.make(boolVar, !lower)
                if (row.guard == Lit.NONE || lit != (row.guard xor 1)) literals.add(lit)
                continue
            }
            val bound = state.boundAt(variable, lower, trail)
            val root = state.rootDomains[variable]
            if (if (lower) bound <= root.min else bound >= root.max) continue
            val atom = if (lower) state.atomVarGe(variable, bound) else state.atomVarLe(variable, bound)
            literals.add(Lit.make(atom, false))
        }
        return literals.toIntArray()
    }

    private companion object {
        private fun buildBoolVars(row: IntegerConflictRow, boolTermCount: Int): IntArray {
            if (boolTermCount == 0) {
                return if (row.guard == Lit.NONE) emptyIntArray() else intArrayOf(Lit.variable(row.guard))
            }
            val guardVar = if (row.guard == Lit.NONE) -1 else Lit.variable(row.guard)
            var guardPresent = guardVar < 0
            for (i in 0 until boolTermCount) {
                if (rowBoolVar(row.variables[i]) == guardVar) {
                    guardPresent = true
                    break
                }
            }
            val size = if (guardPresent) boolTermCount else boolTermCount + 1
            return IntArray(size) { index ->
                if (index < boolTermCount) rowBoolVar(row.variables[index]) else guardVar
            }
        }
    }
}
