package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.ExactLpModel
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
    private val canCharge: (Long) -> Boolean,
    private val observeFrame: ((SearchEvent.FiniteNearestFrame) -> Unit)?,
) {
    private class Frame(val depth: Int, val cutoff: Double, val model: ExactLpModel)

    private class Offer(
        val decision: SearchDecision,
        val owner: LpExactState,
        val frame: Frame,
        val event: SearchEvent.FiniteNearestChild?,
    )

    private var recorded: LpRelaxation? = null
    private var optimalOwner: LpExactState? = null
    private var offer: Offer? = null
    private var lastCommitted: Frame? = null

    fun clear() {
        recorded = null
        optimalOwner = null
        offer = null
    }

    fun clearHistory() {
        lastCommitted = null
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
        depth: Int,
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
        if (offset <= SIDE_TOLERANCE || offset >= 1.0 - SIDE_TOLERANCE) return alternatives
        if (!canCharge(COMPARISON_WORK)) {
            observe("NEAREST_CHILD_UNFUNDED")
            return alternatives
        }
        charge(COMPARISON_WORK)
        observe("NEAREST_CHILD_CHECK")
        val previous = lastCommitted
        val disposition = when {
            cancelled() -> "cancelled"
            owner !== activeOwner() -> "owner-changed"
            previous == null -> "no-prior-frame"
            previous.depth <= depth -> "no-retraction"
            previous.cutoff != cutoff -> "cutoff-changed"
            offset <= 0.5 + SIDE_TOLERANCE -> "ordinary-nearer"
            else -> "proposed"
        }
        observeFrame?.invoke(SearchEvent.FiniteNearestFrame(
            variable.varId, point, cutoff, depth, previous?.depth, previous?.cutoff,
            previous?.let { it.model === owner.baseModel }, disposition,
        ))
        if (disposition == "cancelled" || disposition == "owner-changed") return alternatives
        val event = if (disposition == "proposed") {
            observe("NEAREST_CHILD_PROPOSED")
            SearchEvent.FiniteNearestChild(apply, variable.varId, lower.upper, point, cutoff,
                checkNotNull(previous).depth, depth)
        } else null
        val reverse = event != null && apply
        offer = Offer(if (reverse) upper else lower, owner, Frame(depth, cutoff, owner.baseModel), event)
        return if (reverse) listOf(upper, lower) else alternatives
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
        ) {
            observe("NEAREST_CHILD_COMMIT_DECLINED")
            return null
        }
        lastCommitted = proposed.frame
        observe("NEAREST_CHILD_FRAME_RECORDED")
        val event = proposed.event ?: return null
        observe(if (apply) "NEAREST_CHILD_APPLIED" else "NEAREST_CHILD_WITHHELD")
        return event
    }

    private companion object {
        const val COMPARISON_WORK = 1L
        const val EXACT_MIDPOINT_LIMIT = 4503599627370496.0
        const val SIDE_TOLERANCE = 1e-6
    }
}
