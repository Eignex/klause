package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class LiveJointCapacityProbe(
    val condition: ExactNeighborhoodCondition,
    private val plan: JointCapacityPoseRank,
    private val budget: SourceLpBudget,
    policy: SparseSourceLpPolicy,
) : AutoCloseable {
    private val funding = checkNotNull(budget.funding)
    private val authority = LinearAuthority(budget, retainLp = true, guidancePolicy = policy)
    private val original = plan.scope.scope.condition
    private val lower = original.lower
    private val upper = original.upper
    private var current: SourceProofContext? = null
    private val count = minOf(plan.poses.size, 12)
    private var position = 0
    var declined = false
        private set

    var posesVisited = 0
        private set
    var unresolved = 0
        private set
    var paused = 0
        private set
    val isDone: Boolean get() = declined || position == count || funding.paused

    fun advance(slice: ExecutionControl, owner: ExecutionControl): Sample? {
        if (isDone || slice()) return null
        val scoped = current ?: propose(slice) ?: return null
        // A paid consultation may retain its LP state across slices while the owner stays live.
        val result = authority.advance(scoped, owner, cuts = false)
        if (result.paused || owner()) {
            paused++
            return result.incumbent
        }
        if (result.evidence == null && result.bound == null && result.incumbent == null) {
            unresolved++
        }
        position++
        posesVisited++
        current = null
        return result.incumbent
    }

    private fun propose(stop: ExecutionControl): SourceProofContext? {
        val work = 1L + original.coordinateRestrictionCount + 4L * plan.coordinates.size
        val bytes = 256L + 128L * (original.coordinateRestrictionCount + plan.coordinates.size)
        if (funding.availableWork <= work || !funding.reserveAllocation(bytes)) {
            declined = true
            return null
        }
        budget.observe(preparation = work)
        val mask = plan.poses[position]
        val pins = plan.coordinates.mapIndexed { bit, id ->
            id to if (mask and (1 shl bit) == 0) BigFraction.ZERO else BigFraction.ONE
        }
        if (pins.any { (id, value) ->
                lower[id]?.let { value < it } == true || upper[id]?.let { value > it } == true
            }
        ) {
            position++
            return null
        }
        if (stop()) return null
        val bounds = original.copy(lower = lower + pins, upper = upper + pins)
        return plan.scope.atScope(plan.scope.scope.copy(condition = bounds)).also { current = it }
    }

    override fun close() = authority.close()
}
