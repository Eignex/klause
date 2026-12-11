package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

internal class LpRelativeObjectiveDiagnostic(private val canCharge: (Long) -> Boolean) {
    private class Pending(
        val decision: SearchDecision,
        val owner: LpExactState,
        val event: SearchEvent.RelativeChildScan,
    )

    private var recorded: LpRelaxation? = null
    private var optimalOwner: LpExactState? = null
    private var pending: Pending? = null

    fun clear() {
        recorded = null
        optimalOwner = null
        pending = null
    }

    fun record(relaxation: LpRelaxation) {
        clear()
        recorded = relaxation
    }

    fun optimum(relaxation: LpRelaxation, objective: Double) {
        optimalOwner = relaxation.model.exactState.takeIf { objective.isFinite() && relaxation === recorded }
        clearPending()
    }

    fun clearPending() {
        pending = null
    }

    @Suppress("LongParameterList")
    fun observe(
        variable: VarRef,
        cutoff: Double,
        alternatives: List<SearchDecision>,
        session: PropagationSession,
        objective: LinearObjective,
        point: (Int) -> Double,
        cancelled: ExecutionControl,
        activeOwner: () -> LpExactState?,
    ) {
        clearPending()
        val relaxation = recorded ?: return
        val owner = optimalOwner ?: return
        if (variable !is VarRef.IntVar || !cutoff.isFinite() || alternatives.size != 2 ||
            cancelled() || owner !== activeOwner()
        ) return
        val lower = alternatives[0] as? SearchDecision.IntAtMost ?: return
        val upper = alternatives[1] as? SearchDecision.IntAtLeast ?: return
        val id = variable.varId
        val domain = session.intDomain(id)
        if (lower.variable != id || upper.variable != id || lower.upper != domain.min || upper.lower != domain.max ||
            abs(lower.upper.toDouble()) >= EXACT_MIDPOINT_LIMIT || upper.lower != lower.upper + 1L
        ) return
        val offset = point(id) - lower.upper.toDouble()
        val coefficient = objective.intCoefficientValues.getOrElse(id) { 0L }
        if (!(offset > 0.5 + SIDE_TOLERANCE && offset < 1.0 - SIDE_TOLERANCE) ||
            coefficient <= 0L || coefficient > Long.MAX_VALUE / 2L
        ) return

        val event = SearchEvent.RelativeChildScan(id, offset, coefficient, cutoff)
        val admitted = if (canCharge(relaxation.intColOf.size.toLong() * RIVAL_WORK)) {
            scan(event, relaxation, session, objective, point, cancelled)
        } else event.copy(outcome = "allowance")
        if (admitted != null && !cancelled() && owner === activeOwner()) {
            pending = Pending(lower, owner, admitted)
        }
    }

    private fun scan(
        event: SearchEvent.RelativeChildScan,
        relaxation: LpRelaxation,
        session: PropagationSession,
        objective: LinearObjective,
        point: (Int) -> Double,
        cancelled: ExecutionControl,
    ): SearchEvent.RelativeChildScan? {
        val maxComparableCost = 2L * event.coefficient
        var rivals = 0
        var zero = 0
        var comparableId: Int? = null
        var comparableWeight: Long? = null
        for (id in relaxation.intColOf.indices) {
            if (cancelled()) return null
            if (id == event.variable || relaxation.intColOf[id] < 0 || !session.needsIntDecision(id)) continue
            val domain = session.intDomain(id)
            if (abs(domain.min.toDouble()) >= EXACT_MIDPOINT_LIMIT || domain.max != domain.min + 1L) continue
            val offset = point(id) - domain.min.toDouble()
            if (!(offset > SIDE_TOLERANCE && offset < 1.0 - SIDE_TOLERANCE)) continue
            val weight = objective.intCoefficientValues.getOrElse(id) { 0L }
            when {
                weight == 0L -> zero++
                weight in -maxComparableCost..maxComparableCost -> if (comparableId == null) {
                    comparableId = id
                    comparableWeight = weight
                }
                else -> rivals++
            }
        }
        val outcome = when {
            comparableId != null -> "nonzero-comparable-rival"
            rivals >= 2 -> "separated"
            else -> "too-few-rivals"
        }
        return event.copy(
            outcome = outcome, rival = comparableId, rivalCoefficient = comparableWeight,
            expensive = rivals, zero = zero,
        )
    }

    fun commit(
        decision: SearchDecision,
        cancelled: ExecutionControl,
        activeOwner: LpExactState?,
    ): SearchEvent.RelativeChildScan? {
        val observation = pending ?: return null
        clearPending()
        return observation.event.takeIf {
            observation.decision === decision && observation.owner === optimalOwner &&
                observation.owner === activeOwner && !cancelled()
        }
    }

    companion object {
        fun supports(objective: LinearObjective): Boolean {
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
            return smallestPositive <= Long.MAX_VALUE / 2L && secondMagnitude > 2L * smallestPositive
        }

        private const val RIVAL_WORK = 2L
        private const val EXACT_MIDPOINT_LIMIT = 4503599627370496.0
        private const val SIDE_TOLERANCE = 1e-6
    }
}
