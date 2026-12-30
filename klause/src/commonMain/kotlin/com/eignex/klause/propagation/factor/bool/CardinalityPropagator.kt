package com.eignex.klause.propagation.factor.bool

import com.eignex.klause.factor.bool.internals.PB_NO_LOWER
import com.eignex.klause.factor.bool.internals.PB_NO_UPPER
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.propagation.PropagationState

// `min ≤ Σ literals(i) ≤ max`. A side that no assignment can miss is left open.
// Session-level propagation runs through `BasePbRows`; direct `propagate` serves isolated calls.
internal class CardinalityPropagator(
    literals: IntArray,
    min: Int,
    max: Int,
) : PseudoBooleanPropagator(
    UnitConsts(literals.size),
    literals,
    lower = if (min > 0) min.toLong() else PB_NO_LOWER,
    upper = if (max < literals.size) max.toLong() else PB_NO_UPPER,
) {
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.basePbRows?.conflictClause(factorId) ?: super.conflictReason(state, factorId)

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray = checkNotNull(state.basePbRows).explain(payload, atTrail, atLevel)
}
