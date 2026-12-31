package com.eignex.klause.propagation.factor.bool

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.PB_NO_LOWER
import com.eignex.klause.factor.bool.internals.PB_NO_UPPER
import com.eignex.klause.factor.bool.internals.lower
import com.eignex.klause.factor.bool.internals.upper
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.LongConsts
import com.eignex.klause.propagation.LearnedPropagator
import com.eignex.klause.propagation.PbAccumulator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.explainPbRow
import com.eignex.klause.propagation.factor.bool.internals.pbConflictAntecedents
import com.eignex.klause.propagation.factor.bool.internals.propagatePbBounds
import com.eignex.klause.propagation.longAt
import com.eignex.util.arrays.emptyIntArray

@InternalKlauseApi
open class PseudoBooleanPropagator(
    private val coefficients: LongConstList,
    val literals: IntArray,
    private val lower: Long,
    private val upper: Long,
) : Propagator {

    override fun propagate(state: PropagationState, factorId: Int): Boolean =
        propagatePbBounds(state, coefficients, literals, lower, upper)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        pbConflictAntecedents(state, coefficients, literals, lower, upper)

    fun loadReason(acc: PbAccumulator, forcedLit: Int, state: PropagationState): Boolean =
        loadPseudoBooleanReason(acc, forcedLit, state, coefficients, literals, lower, upper)
}

// The compiled model's factor ID gives the immutable row without another object per row.
// Session-level propagation runs through [BasePbRows]; direct [propagate] serves isolated propagator calls.
internal object IndexedPseudoBooleanPropagator : Propagator {
    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val source = state.problem.factors[factorId] as PseudoBoolean
        val words = checkNotNull(source.integerConstants)
        val op = source.op
        return propagatePbBounds(
            state, words.coefficients, source.literals, op.lower(words.bound), op.upper(words.bound),
        )
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        state.basePbRows?.conflictClause(factorId)?.let { return it }
        val source = state.problem.factors[factorId] as PseudoBoolean
        val words = checkNotNull(source.integerConstants)
        val op = source.op
        return pbConflictAntecedents(
            state, words.coefficients, source.literals, op.lower(words.bound), op.upper(words.bound),
        )
    }

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray = checkNotNull(state.basePbRows).explain(payload, atTrail, atLevel)
}

// A row with both bounds loads the half that forced the literal, or the violated half for a conflict seed.
internal fun loadPseudoBooleanReason(
    acc: PbAccumulator,
    forcedLit: Int,
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    lower: Long,
    upper: Long,
): Boolean {
    val ge = when {
        lower == PB_NO_LOWER && upper == PB_NO_UPPER -> return false
        lower == PB_NO_LOWER -> false
        upper == PB_NO_UPPER -> true
        forcedLit == Lit.NONE -> geSideViolated(state, coefficients, literals, lower)
        else -> forcedByGeSide(forcedLit, coefficients, literals)
    }
    if (ge) return acc.loadPb(coefficients, literals, geBound = lower)
    // `Σ w·ℓ ≤ upper` as its `≥` complement `Σ w·¬ℓ ≥ (Σw − upper)`.
    var sum = 0L
    for (i in literals.indices) sum += coefficients.at(i)
    val flipped = IntArray(literals.size) { literals[it] xor 1 }
    return acc.loadPb(coefficients, flipped, geBound = sum - upper)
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

// Learned compact pseudo-Boolean row `Σ weights(k)·literals(k) ≥ bound`, stored in descending weight order.
// General-lane propagation and static postings are owned by `GeneralPbRows` on the session state.
internal class WatchedPseudoBooleanPropagator(
    override val boolVars: IntArray,
    internal val weights: LongArray,
    literals: IntArray,
    internal val boundValue: Long,
    internal val limit: Long = weights.fold(0L) { acc, w -> acc + w } - boundValue,
) : PseudoBooleanPropagator(LongConsts(weights), literals, lower = boundValue, upper = PB_NO_UPPER), LearnedPropagator {

    override val intVars: IntArray get() = emptyIntArray()

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val pbRows = state.generalPbRows ?: return super<PseudoBooleanPropagator>.propagate(state, factorId)
        return pbRows.checkFactorImmediate(factorId)
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.generalPbRows?.conflictClause(factorId) ?: super<PseudoBooleanPropagator>.conflictReason(state, factorId)

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        val excludedTerm = payload[0]
        val excess = longAt(payload, 1)
        return explainPbRow(state, literals, weights, excludedTerm, excess, atTrail, atLevel)
    }
}
