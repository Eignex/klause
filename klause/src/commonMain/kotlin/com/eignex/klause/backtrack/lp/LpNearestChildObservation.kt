package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

internal class LpNearestChildObservation(
    private val canCharge: (Long) -> Boolean,
) {
    private class Offer(
        val decision: SearchDecision,
        val owner: LpExactState,
        val event: SearchEvent.FiniteNearestChild,
    )

    private var recorded: LpRelaxation? = null
    private var primal: DoubleArray? = null
    private var duals: DoubleArray? = null
    private var optimalOwner: LpExactState? = null
    private var offer: Offer? = null

    fun clear() {
        recorded = null
        primal = null
        duals = null
        optimalOwner = null
        offer = null
    }

    fun record(relaxation: LpRelaxation, point: DoubleArray, prices: DoubleArray) {
        clear()
        recorded = relaxation
        primal = point.copyOf()
        duals = prices.copyOf()
    }

    fun optimum(relaxation: LpRelaxation, objective: Double) {
        optimalOwner = relaxation.model.exactState.takeIf { objective.isFinite() && relaxation === recorded }
        clearOffer()
    }

    fun clearOffer() {
        offer = null
    }

    fun observe(
        variable: VarRef,
        point: Double,
        cutoff: Double,
        alternatives: List<SearchDecision>,
        cancelled: ExecutionControl,
        activeOwner: () -> LpExactState?,
    ) {
        clearOffer()
        val owner = optimalOwner ?: return
        if (variable !is VarRef.IntVar || !point.isFinite() || !cutoff.isFinite() ||
            alternatives.size != 2 || cancelled() || owner !== activeOwner()
        ) return
        val lower = alternatives[0] as? SearchDecision.IntAtMost ?: return
        val upper = alternatives[1] as? SearchDecision.IntAtLeast ?: return
        if (lower.variable != variable.varId || upper.variable != variable.varId ||
            abs(lower.upper.toDouble()) >= EXACT_MIDPOINT_LIMIT || upper.lower != lower.upper + 1
        ) return

        val offset = point - lower.upper.toDouble()
        if (offset <= 0.5 + SIDE_TOLERANCE || offset >= 1.0 - SIDE_TOLERANCE ||
            cancelled() || owner !== activeOwner()
        ) return
        val relaxation = recorded ?: return
        val coordinates = primal ?: return
        val prices = duals ?: return
        val column = relaxation.intColOf.getOrElse(variable.varId) { -1 }
        val model = relaxation.model
        val pressure = finiteChildRowPressure(model, coordinates, column, 1.0 - offset)
        val support = finiteChildPriceSupport(model, prices, column)
        offer = Offer(lower, owner, SearchEvent.FiniteNearestChild(
            canCharge(1L), variable.varId, lower.upper, point, cutoff,
            pressure.lower, pressure.upper, pressure.tied, pressure.uncertain,
            pressure.lowerRepair, pressure.upperRepair, support.lower, support.upper))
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
        return proposed.event
    }

    private companion object {
        const val EXACT_MIDPOINT_LIMIT = 4503599627370496.0
        const val SIDE_TOLERANCE = 1e-6
    }
}
