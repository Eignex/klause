package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

internal class LpRelativeObjectiveChildOrder(
    private val apply: Boolean,
    private val observe: (String) -> Unit,
    private val charge: (Long) -> Unit,
    private val canCharge: (Long) -> Boolean,
    private val secondObjectiveMagnitude: Long?,
) {
    private class Offer(
        val decision: SearchDecision,
        val owner: LpExactState,
    )

    private var recorded: LpRelaxation? = null
    private var optimalOwner: LpExactState? = null
    private var offer: Offer? = null
    private var previousVeto = -1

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

    @Suppress("LongParameterList")
    fun order(
        variable: VarRef,
        cutoff: Double,
        alternatives: List<SearchDecision>,
        session: PropagationSession,
        objective: LinearObjective,
        point: (Int) -> Double,
        cancelled: ExecutionControl,
        activeOwner: () -> LpExactState?,
    ): List<SearchDecision> {
        clearOffer()
        val relaxation = recorded ?: return alternatives
        val owner = optimalOwner ?: return alternatives
        if (variable !is VarRef.IntVar || !cutoff.isFinite() || alternatives.size != 2 ||
            cancelled() || owner !== activeOwner()
        ) return alternatives
        val lower = alternatives[0] as? SearchDecision.IntAtMost ?: return alternatives
        val upper = alternatives[1] as? SearchDecision.IntAtLeast ?: return alternatives
        val id = variable.varId
        val domain = session.intDomain(id)
        if (lower.variable != id || upper.variable != id || lower.upper != domain.min || upper.lower != domain.max ||
            abs(lower.upper.toDouble()) >= EXACT_MIDPOINT_LIMIT || upper.lower != lower.upper + 1L
        ) return alternatives
        val offset = point(id) - lower.upper.toDouble()
        val coefficient = objective.intCoefficientValues.getOrElse(id) { 0L }
        if (!(offset > 0.5 + SIDE_TOLERANCE && offset < 1.0 - SIDE_TOLERANCE) ||
            coefficient <= 0L || coefficient > Long.MAX_VALUE / 2L
        ) return alternatives

        val maxComparableCost = 2L * coefficient
        val scanWork = relaxation.intColOf.size.toLong() * RIVAL_WORK
        if (!canCharge(scanWork)) {
            observe("RELATIVE_CHILD_BUDGET")
            return alternatives
        }
        observe("RELATIVE_CHILD_CHECK")
        val objectiveMagnitude = secondObjectiveMagnitude
        if (objectiveMagnitude != null && objectiveMagnitude <= maxComparableCost) {
            observe("RELATIVE_CHILD_DIAGNOSTIC_ENVELOPE")
        }
        if (!separated(id, relaxation, session, objective, point, maxComparableCost, cancelled) ||
            cancelled() || owner !== activeOwner()
        ) return alternatives

        observe("RELATIVE_CHILD_PROPOSED")
        val decision = if (apply) upper else lower
        offer = Offer(decision, owner)
        return if (apply) listOf(upper, lower) else alternatives
    }

    @Suppress("LongParameterList")
    private fun separated(
        selected: Int,
        relaxation: LpRelaxation,
        session: PropagationSession,
        objective: LinearObjective,
        point: (Int) -> Double,
        maxComparableCost: Long,
        cancelled: ExecutionControl,
    ): Boolean {
        val cached = previousVeto
        val canTryCached = cached in relaxation.intColOf.indices && cached != selected
        val cachedVeto = canTryCached && liveFractionalRival(cached, relaxation, session, point) &&
            objective.intCoefficientValues.getOrElse(cached) { 0L } in -maxComparableCost..maxComparableCost
        var rivals = 0
        for (id in relaxation.intColOf.indices) {
            if (cancelled()) {
                observe("RELATIVE_CHILD_DIAGNOSTIC_CANCELLED")
                return false
            }
            charge(RIVAL_WORK)
            if (id == selected || !liveFractionalRival(id, relaxation, session, point)) continue
            val weight = objective.intCoefficientValues.getOrElse(id) { 0L }
            if (weight in -maxComparableCost..maxComparableCost) {
                if (cachedVeto) {
                    observe("RELATIVE_CHILD_DIAGNOSTIC_MEMO_SAVED_$id")
                } else {
                    if (canTryCached && id < cached) observe("RELATIVE_CHILD_DIAGNOSTIC_MEMO_EXTRA")
                    previousVeto = id
                }
                observe(if (weight == 0L) "RELATIVE_CHILD_DIAGNOSTIC_ZERO_VETO" else
                    "RELATIVE_CHILD_DIAGNOSTIC_NONZERO_VETO")
                return false
            }
            rivals++
        }
        if (rivals < 2) observe("RELATIVE_CHILD_DIAGNOSTIC_TOO_FEW_RIVALS")
        return rivals >= 2
    }

    private fun liveFractionalRival(
        id: Int,
        relaxation: LpRelaxation,
        session: PropagationSession,
        point: (Int) -> Double,
    ): Boolean {
        if (relaxation.intColOf.getOrElse(id) { -1 } < 0 || !session.needsIntDecision(id)) return false
        val domain = session.intDomain(id)
        if (abs(domain.min.toDouble()) >= EXACT_MIDPOINT_LIMIT || domain.max != domain.min + 1L) return false
        val offset = point(id) - domain.min.toDouble()
        return offset > SIDE_TOLERANCE && offset < 1.0 - SIDE_TOLERANCE
    }

    fun commit(
        decision: SearchDecision,
        cancelled: ExecutionControl,
        activeOwner: LpExactState?,
    ) {
        val proposed = offer ?: return
        clearOffer()
        if (proposed.decision !== decision || proposed.owner !== optimalOwner ||
            proposed.owner !== activeOwner || cancelled()
        ) return
        observe(if (apply) "RELATIVE_CHILD_APPLIED" else "RELATIVE_CHILD_WITHHELD")
    }

    companion object {
        // The global coefficient range is an upper envelope for every live LP split.
        fun supports(objective: LinearObjective): Boolean = admittedSecondMagnitude(objective) != null

        fun admittedSecondMagnitude(objective: LinearObjective): Long? {
            var smallestPositive = Long.MAX_VALUE
            var largestMagnitude = 0L
            var secondMagnitude = 0L
            for (coefficient in objective.intCoefficientValues) {
                if (coefficient > 0L) smallestPositive = minOf(smallestPositive, coefficient)
                val magnitude = if (coefficient == Long.MIN_VALUE) Long.MAX_VALUE else abs(coefficient)
                if (magnitude >= largestMagnitude) {
                    secondMagnitude = largestMagnitude
                    largestMagnitude = magnitude
                } else {
                    secondMagnitude = maxOf(secondMagnitude, magnitude)
                }
            }
            return secondMagnitude.takeIf {
                smallestPositive <= Long.MAX_VALUE / 2L && it > 2L * smallestPositive
            }
        }

        private const val RIVAL_WORK = 2L
        private const val EXACT_MIDPOINT_LIMIT = 4503599627370496.0
        private const val SIDE_TOLERANCE = 1e-6
    }
}
