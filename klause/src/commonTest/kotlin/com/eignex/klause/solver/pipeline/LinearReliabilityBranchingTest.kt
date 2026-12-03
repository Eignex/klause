package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.LinearCheckedSplit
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
    fun `a paid pair should corroborate observations from a different parent`() {
        val policy = paidSeedPolicy()
        val candidate = candidates[1]
        assertNull(policy.recommend(candidates))
        val next = scope.copy(condition = scope.condition.bound(independent, BigFraction.ONE, upper = false))

        recordChildren(policy, 1, next)
        var seeded = false

        assertEquals(candidate, policy.recommend(candidates) { seeded = true })
        assertEquals(true, seeded)
    }

    @Test
    fun `ordinary observations at the paid parent should not count as corroboration`() {
        val policy = paidSeedPolicy()

        recordChildren(policy, 1, scope)

        assertNull(policy.recommend(candidates))
    }

    private fun paidSeedPolicy(): LinearReliabilityBranching {
        val funding = SourceLpFunding(6_000_000L, 16_000_000L).also {
            it.grant(6_000_000L)
            it.charge(4_300_000L)
        }
        val policy = policy(funding)
        val first = scope.copy(condition = scope.condition.bound(independent, BigFraction.ZERO, upper = false))
        recordChildren(policy, 0, first)
        recordChildren(policy, 1, first, listOf(true))
        val next = scope.copy(condition = scope.condition.bound(independent, BigFraction.ONE, upper = false))
        recordChildren(policy, 0, next)
        val candidate = candidates[1]

        assertNull(policy.probe(candidates, bound(scope, 0L), scope.condition, training = true) { selected, _, _ ->
            assertEquals(candidate, selected)
            val below = scope.copy(condition = scope.condition.bound(candidate.first, BigFraction.ZERO, upper = true))
            val above = scope.copy(condition = scope.condition.bound(candidate.first, BigFraction.ONE, upper = false))
            LinearCheckedSplit(bound(below, 3L), bound(above, 3L))
        })
        return policy
    }

    private fun recordPairedChildren(policy: LinearReliabilityBranching, region: Long) {
        val parentScope = scope.copy(condition = scope.condition.bound(independent, BigFraction.ofLong(region),
            upper = false))
        for (index in candidates.indices) recordChildren(policy, index, parentScope)
    }

    private fun recordChildren(
        policy: LinearReliabilityBranching, index: Int, parentScope: SourceScope,
        directions: List<Boolean> = listOf(true, false),
    ) {
        val candidate = candidates[index]
        val parent = assertNotNull(policy.parent(candidate, bound(parentScope, 0L), parentScope.condition))
        for (upper in directions) {
            policy.beginObservation()
            val endpoint = if (upper) BigFraction.ZERO else BigFraction.ONE
            val child = parentScope.copy(condition = parentScope.condition.bound(candidate.first, endpoint, upper))
            policy.observeChild(parent, upper, bound(child, 1L + index * 2L), child.condition, 10L)
        }
    }

    private fun bound(scope: SourceScope, value: Long): SourceEvidence =
        SourceEvidence(scope, SourceClaim.Bound(BigFraction.ofLong(value)), SourceDerivation.Premise("checked"))

    private fun policy(
        funding: SourceLpFunding = SourceLpFunding(1_000_000L, 1_000_000L).also { it.grant(1_000_000L) },
    ): LinearReliabilityBranching {
        return LinearReliabilityBranching(scope, SourceLpBudget(funding = funding), funding,
            ExecutionControl.Never) { _, _ -> }
    }
}
