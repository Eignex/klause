package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.pbConflictAntecedents
import com.eignex.klause.factor.bool.internals.propagatePbBounds
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.LongConsts
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.LearnedPropagator
import com.eignex.klause.propagation.PbAccumulator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.installLitWatch
import com.eignex.klause.propagation.removeBoolWatch
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal open class PseudoBooleanPropagator(
    private val coefficients: LongConstList,
    val literals: IntArray,
    private val op: PbOp,
    private val bound: Long,
) : Propagator {

    override fun propagate(state: PropagationState, factorId: Int): Boolean =
        propagatePbBounds(state, coefficients, literals, op, bound)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        pbConflictAntecedents(state, coefficients, literals, op, bound)

    fun loadReason(acc: PbAccumulator, forcedLit: Int, state: PropagationState): Boolean =
        loadPseudoBooleanReason(acc, forcedLit, state, coefficients, literals, op, bound)
}

// The compiled model's factor ID gives the immutable row without another object per row.
internal object IndexedPseudoBooleanPropagator : Propagator {
    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val source = state.problem.factors[factorId] as PseudoBoolean
        val words = checkNotNull(source.integerConstants)
        return propagatePbBounds(state, words.coefficients, source.literals, source.op, words.bound)
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val source = state.problem.factors[factorId] as PseudoBoolean
        val words = checkNotNull(source.integerConstants)
        return pbConflictAntecedents(state, words.coefficients, source.literals, source.op, words.bound)
    }
}

// An EQ loads the half that forced the literal, or the violated half for a conflict seed.
internal fun loadPseudoBooleanReason(
    acc: PbAccumulator,
    forcedLit: Int,
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    op: PbOp,
    bound: Long,
): Boolean {
    val ge = when (op) {
        PbOp.GE -> true
        PbOp.LE -> false
        PbOp.EQ -> if (forcedLit == Lit.NONE) {
            geSideViolated(state, coefficients, literals, bound)
        } else {
            forcedByGeSide(forcedLit, coefficients, literals)
        }
    }
    if (ge) return acc.loadPb(coefficients, literals, geBound = bound)
    // `Σ w·ℓ ≤ bound` as its `≥` complement `Σ w·¬ℓ ≥ (Σw − bound)`.
    var sum = 0L
    for (i in literals.indices) sum += coefficients.at(i)
    val flipped = IntArray(literals.size) { literals[it] xor 1 }
    return acc.loadPb(coefficients, flipped, geBound = sum - bound)
}

private fun geSideViolated(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    bound: Long,
): Boolean {
    var nonFalseSum = 0L
    for (i in literals.indices) {
        val b = state.boolValues[Lit.variable(literals[i])]
        if (b == null || Lit.evaluate(literals[i], b)) nonFalseSum += coefficients.at(i)
    }
    return nonFalseSum < bound
}

private fun forcedByGeSide(forcedLit: Int, coefficients: LongConstList, literals: IntArray): Boolean {
    val v = Lit.variable(forcedLit)
    var coefficient = 0L
    for (index in literals.indices) {
        val literal = literals[index]
        if (Lit.variable(literal) == v) {
            val weight = coefficients.at(index)
            coefficient += if (Lit.isPositive(literal)) weight else -weight
        }
    }
    return (coefficient > 0) == Lit.isPositive(forcedLit)
}

// Weighted watches (Chai and Kuehlmann, "A fast pseudo-Boolean constraint solver", IEEE TCAD 24(3),
// 2005, https://doi.org/10.1109/TCAD.2004.842808) cover every possible single-literal deduction
// while the non-false watched weight is at least bound + maxCoeff.
internal class WatchedPseudoBooleanPropagator(
    override val boolVars: IntArray,
    internal val weights: LongArray,
    literals: IntArray,
    bound: Long,
) : PseudoBooleanPropagator(LongConsts(weights), literals, PbOp.GE, bound), LearnedPropagator {

    override val intVars: IntArray get() = emptyIntArray()

    // Greedy pick order for the smallest covering watch set.
    internal val byWeightDesc: IntArray = argsortBy(literals.size) { a, b -> weights[b].compareTo(weights[a]) }
    private val watchTarget: Long = bound + if (byWeightDesc.isEmpty()) 0L else weights[byWeightDesc[0]]

    fun selectWatched(state: PropagationState): IntArray = selectCover(state).first

    private fun selectCover(state: PropagationState): Pair<IntArray, Boolean> {
        val out = IntArrayList(byWeightDesc.size)
        var sum = 0L
        for (idx in byWeightDesc) {
            val lit = literals[idx]
            if (state.litFalse(lit)) continue
            out.add(lit)
            sum += weights[idx]
            if (sum >= watchTarget) return out.toIntArray() to true
        }
        return out.toIntArray() to false
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val old = state.refPayload[factorId] as? IntArray ?: emptyIntArray()
        val (next, covered) = selectCover(state)
        // Safe to mutate the watcher index: propagate runs after the wakeup walk over the fired literal's list.
        if (old.size <= 8 && next.size <= 8) {
            for (lit in old) if (!next.contains(lit)) state.removeBoolWatch(factorId, lit)
            for (lit in next) if (!old.contains(lit)) state.installLitWatch(lit, factorId)
        } else {
            val nextSet = IntHashSet(next.size)
            for (lit in next) nextSet.add(lit)
            val oldSet = IntHashSet(old.size)
            for (lit in old) {
                oldSet.add(lit)
                if (!nextSet.contains(lit)) state.removeBoolWatch(factorId, lit)
            }
            for (lit in next) if (!oldSet.contains(lit)) state.installLitWatch(lit, factorId)
        }
        state.refPayload[factorId] = next
        // An uncovered set watches every non-false literal so any further change re-fires.
        return covered || super<PseudoBooleanPropagator>.propagate(state, factorId)
    }
}
