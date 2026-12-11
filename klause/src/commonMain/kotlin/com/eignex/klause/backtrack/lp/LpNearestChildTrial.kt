package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

internal class LpNearestChildTrial(
    private val apply: Boolean,
    private val observe: (String) -> Unit,
    private val charge: (Long) -> Unit,
) {
    private class Offer(
        val decision: SearchDecision,
        val owner: LpExactState,
        val event: SearchEvent.FiniteNearestChild,
    )

    private var recorded: LpRelaxation? = null
    private var optimalOwner: LpExactState? = null
    private var offer: Offer? = null

    fun clear() {
        recorded = null
        optimalOwner = null
        offer = null
    }

    fun record(relaxation: LpRelaxation) {
        clear()
        recorded = relaxation
    }

    fun optimum(relaxation: LpRelaxation, objective: Double) {
        optimalOwner = relaxation.model.exactState.takeIf { objective.isFinite() && relaxation === recorded }
        clearOffer()
    }

    fun clearOffer() {
        offer = null
    }

    fun order(
        variable: VarRef,
        point: Double,
        cutoff: Double,
        alternatives: List<SearchDecision>,
        cancelled: ExecutionControl,
        activeOwner: () -> LpExactState?,
    ): List<SearchDecision> {
        clearOffer()
        val owner = optimalOwner ?: return alternatives
        if (variable !is VarRef.IntVar || !point.isFinite() || !cutoff.isFinite() ||
            alternatives.size != 2 || cancelled() || owner !== activeOwner()
        ) return alternatives
        val lower = alternatives[0] as? SearchDecision.IntAtMost ?: return alternatives
        val upper = alternatives[1] as? SearchDecision.IntAtLeast ?: return alternatives
        if (lower.variable != variable.varId || upper.variable != variable.varId ||
            abs(lower.upper.toDouble()) >= EXACT_MIDPOINT_LIMIT || upper.lower != lower.upper + 1
        ) return alternatives

        charge(1L)
        observe("NEAREST_CHILD_CHECK")
        val offset = point - lower.upper.toDouble()
        if (offset <= 0.5 + SIDE_TOLERANCE || offset >= 1.0 - SIDE_TOLERANCE ||
            cancelled() || owner !== activeOwner()
        ) return alternatives

        observe("NEAREST_CHILD_PROPOSED")
        val decision = if (apply) upper else lower
        offer = Offer(decision, owner, SearchEvent.FiniteNearestChild(apply, variable.varId, lower.upper, point, cutoff))
        return if (apply) listOf(upper, lower) else alternatives
    }

    fun commit(
        decision: SearchDecision,
        cancelled: ExecutionControl,
        activeOwner: LpExactState?,
    ): SearchEvent.FiniteNearestChild? {
        val proposed = offer ?: return null
        clearOffer()
        if (proposed.decision !== decision || proposed.owner !== optimalOwner ||
            proposed.owner !== activeOwner || cancelled()
        ) return null
        observe(if (apply) "NEAREST_CHILD_APPLIED" else "NEAREST_CHILD_WITHHELD")
        return proposed.event
    }

    private companion object {
        const val EXACT_MIDPOINT_LIMIT = 4503599627370496.0
        const val SIDE_TOLERANCE = 1e-6
    }
}
