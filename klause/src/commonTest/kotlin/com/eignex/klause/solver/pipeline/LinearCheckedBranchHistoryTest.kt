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
    fun `a challenger should replace source order when both checked directions gain more per unit of work`() {
        assertEquals(1, recommendationAt(0L)?.first?.id)
    }

    @Test
    fun `a checked child gain should not rank branches at another parent bound`() {
        assertNull(recommendationAt(1L))
    }

    @Test
    fun `children of different parents should not train a directional pair`() {
        assertNull(recommendationAt(0L, paired = false))
    }

    private fun recommendationAt(parentBound: Long, paired: Boolean = true): LinearFractionalCoordinate? {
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
                val gain = if (coordinate.id == 0) 3L else 2L
                val work = if (coordinate.id == 0) 20L else 10L
                val below = scope.condition.bound(coordinate, BigFraction.ZERO, true)
                val above = scope.condition.bound(coordinate, BigFraction.ONE, false)
                history.observeChild(parent, true, bound(coordinate, true, gain, below), below, work)
                val upperParent = if (paired) parent else {
                    assertNotNull(history.parent(candidate, bound(coordinate, true, 0L, scope.condition),
                        scope.condition))
                }
                history.observeChild(upperParent, false, bound(coordinate, false, gain, above), above, work)
            }
        }

        return history.recommend(candidates, bound(candidates.first().first, true, parentBound, scope.condition),
            scope.condition)
    }
}
