package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LinearCheckedBranchHistoryTest {
    @Test
    fun `a challenger with stronger gain and gain per work should replace source order`() {
        assertEquals(1, assertNotNull(recommendation(challengerGain = 4L)).first.id)
    }

    @Test
    fun `a faster challenger with weaker gain should keep source order`() {
        assertNull(recommendation(challengerGain = 2L))
    }

    private fun recommendation(challengerGain: Long): LinearFractionalCoordinate? {
        val scope = SourceScope(SourceRevision("branches", "exact"),
            objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))
        val funding = SourceLpFunding(1_000_000L, 1_000_000L).apply { grant(1_000_000L) }
        val history = LinearCheckedBranchHistory(scope, SourceLpBudget(funding = funding), funding,
            ExecutionControl.Never) { _, _ -> }
        val fraction = BigFraction.ofLong(2).reciprocal()
        val candidates = List(2) { SourceCoordinate(SourceCoordinate.Kind.Integer, it) to fraction }
        fun bound(coordinate: SourceCoordinate, down: Boolean, value: Long, condition: SourceCondition) =
            SourceEvidence(scope.copy(condition = condition),
                SourceClaim.Bound(SourceValue.Rational(BigFraction.ofLong(value))),
                SourceDerivation.Assumption(coordinate, down))
        repeat(2) {
            for (candidate in candidates) {
                val coordinate = candidate.first
                history.beginObservation()
                val parent = assertNotNull(history.parent(candidate, bound(coordinate, true, 0L, scope.condition),
                    scope.condition))
                val gain = if (coordinate.id == 0) 3L else challengerGain
                val work = if (coordinate.id == 0) 20L else 10L
                val below = scope.condition.bound(coordinate, BigFraction.ZERO, true)
                val above = scope.condition.bound(coordinate, BigFraction.ONE, false)
                history.observeChild(parent, true, bound(coordinate, true, gain, below), below, work)
                history.observeChild(parent, false, bound(coordinate, false, gain, above), above, work)
            }
        }

        return history.recommend(candidates)
    }
}
