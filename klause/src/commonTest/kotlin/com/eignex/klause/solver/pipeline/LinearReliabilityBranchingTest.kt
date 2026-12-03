package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LinearReliabilityBranchingTest {
    private val half = BigFraction.ofLong(2).reciprocal()
    private val candidates = List(2) { SourceCoordinate(SourceCoordinate.Kind.Integer, it) to half }
    private val independent = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
    private val scope = SourceScope(SourceRevision("branches", "exact"),
        objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))

    @Test
    fun `only a separated candidate with corroborated child bounds should replace source order`() {
        val policy = policy()
        recordPairedChildren(policy, 0L)
        assertNull(policy.recommend(candidates))

        recordPairedChildren(policy, 1L)

        assertEquals(candidates[1], policy.recommend(candidates))
    }

    @Test
    fun `an inherited bound should not become an owned parent observation`() {
        val policy = policy()
        val child = scope.condition.bound(independent, BigFraction.ONE, upper = false)

        val parent = policy.parent(candidates.first(), bound(scope, 0L), child)

        assertNull(parent)
    }

    @Test
    fun `corroborated higher child allocation can preserve source order`() {
        val policy = policy()
        recordPairedChildren(policy, 0L, challengerAllocation = 40L)
        recordPairedChildren(policy, 1L, challengerAllocation = 40L)

        assertNull(policy.recommend(candidates))
    }

    private fun recordPairedChildren(policy: LinearReliabilityBranching, region: Long, challengerAllocation: Long = 10L) {
        val parentScope = scope.copy(condition = scope.condition.bound(independent, BigFraction.ofLong(region),
            upper = false))
        for ((index, candidate) in candidates.withIndex()) {
            val parent = assertNotNull(policy.parent(candidate, bound(parentScope, 0L), parentScope.condition))
            for (upper in listOf(true, false)) {
                policy.beginObservation()
                val endpoint = if (upper) BigFraction.ZERO else BigFraction.ONE
                val child = parentScope.copy(condition = parentScope.condition.bound(candidate.first, endpoint, upper))
                val allocation = if (index == 0) 10L else challengerAllocation
                policy.observeChild(parent, upper, bound(child, 1L + index * 2L), child.condition, 10L, allocation)
            }
        }
    }

    private fun bound(scope: SourceScope, value: Long): SourceEvidence =
        SourceEvidence(scope, SourceClaim.Bound(BigFraction.ofLong(value)), SourceDerivation.Premise("checked"))

    private fun policy(): LinearReliabilityBranching {
        val funding = SourceLpFunding(1_000_000L, 1_000_000L).also { it.grant(1_000_000L) }
        return LinearReliabilityBranching(scope, SourceLpBudget(funding = funding), funding,
            ExecutionControl.Never) { _, _ -> }
    }
}
