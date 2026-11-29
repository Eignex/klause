package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpDirectionalGain
import com.eignex.klause.lp.engine.LpProbeMetrics
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class LinearReliabilityBranchingTest {
    @Test
    fun `a completed probe should need corroboration from another parent before changing the split`() {
        val scope = SourceScope(SourceRevision("branches", "exact"),
            objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))
        val funding = SourceLpFunding(10_000_000L, 100_000_000L).also { it.grant(10_000_000L) }
        val policy = LinearReliabilityBranching(scope, SourceLpBudget(funding = funding), funding,
            ExecutionControl.Never) { _, _ -> }
        val half = BigFraction.ofLong(2).reciprocal()
        val candidates = List(2) { SourceCoordinate(SourceCoordinate.Kind.Integer, it) to half }
        val probe: LinearDirectionalProbe = { wanted, _, _, report ->
            report(LpProbeMetrics(32L, 32L, wanted.size * 2))
            wanted.map { (coordinate, _) ->
                if (coordinate.id == 0) LpDirectionalGain(1.0, 1.0) else LpDirectionalGain(3.0, 3.0)
            }
        }

        policy.beginObservation()
        assertNull(policy.recommend(candidates, probe))
        assertNull(policy.recommend(candidates, probe))
        policy.beginObservation()

        assertEquals(candidates[1], policy.recommend(candidates, probe))
    }
}
