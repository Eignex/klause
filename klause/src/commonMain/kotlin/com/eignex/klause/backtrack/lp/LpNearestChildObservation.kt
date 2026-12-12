package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.extent
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

internal class LpNearestChildObservation(
    private val apply: Boolean,
    private val canCharge: (Long) -> Boolean,
    private val charge: (Long) -> Unit,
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

        val offset = point - lower.upper.toDouble()
        if (offset <= 0.5 + SIDE_TOLERANCE || offset >= 1.0 - SIDE_TOLERANCE ||
            cancelled() || owner !== activeOwner()
        ) return alternatives
        val relaxation = recorded ?: return alternatives
        val coordinates = primal ?: return alternatives
        val prices = duals ?: return alternatives
        val column = relaxation.intColOf.getOrElse(variable.varId) { -1 }
        val model = relaxation.model
        val view = model.doubleView ?: return alternatives
        if (column !in 0 until model.n || coordinates.size != model.n || prices.size != model.m) return alternatives
        val priceWork = 1L + view.colPtr[column + 1] - view.colPtr[column]
        if (!canCharge(priceWork)) return alternatives
        charge(priceWork)
        val support = finiteChildPriceSupport(model, prices, column, cancelled) ?: return alternatives
        val priceDeclined = support.lower == 0 || support.upper == 0
        val work = 2L * model.extent()
        val funded = !priceDeclined && canCharge(work)
        val pressure = if (funded) {
            charge(work)
            finiteChildRowPressure(model, coordinates, column, 1.0 - offset, cancelled) ?: return alternatives
        } else FiniteChildRowPressure(0, 0, 0, 0)
        if (cancelled() || owner !== activeOwner()) return alternatives

        val proposed = funded && pressure.lower > 0 && pressure.upper > 0 && pressure.uncertain == 0 &&
            pressure.lowerRepair >= 0.001 && pressure.upperRepair < pressure.lowerRepair / 2.0
        val applied = proposed && apply
        offer = Offer(if (applied) upper else lower, owner, SearchEvent.FiniteNearestChild(
            funded, variable.varId, lower.upper, point, cutoff,
            pressure.lower, pressure.upper, pressure.tied, pressure.uncertain,
            pressure.lowerRepair, pressure.upperRepair, support.lower, support.upper,
            work, proposed, applied, priceWork, priceDeclined))
        return if (applied) listOf(upper, lower) else alternatives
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
