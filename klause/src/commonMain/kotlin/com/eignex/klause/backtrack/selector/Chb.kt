package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.DecisionHeap
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.forEachImplicated
import com.eignex.util.arrays.emptyLongArray
import kotlin.random.Random

/**
 * Conflict-history branching using exponential recency weighted averages (Liang, Ganesh,
 * Poupart and Czarnecki, "Learning Rate Based Branching Heuristic for SAT Solvers", SAT 2016,
 * https://doi.org/10.1007/978-3-319-40970-2_9).
 * Each variable carries `Q(v) ← (1 − α)·Q(v) + α·r`, with
 * `r = multiplier / (conflicts − lastConflict(v) + 1)`.
 *
 * Each conflict decays α from [alphaStart] by [alphaStep] to [alphaFloor] and rewards reason variables and
 * the failed decision with [conflictReward]; assignments earn [assignReward], discounted by conflict
 * recency. Scores survive restarts.
 */
class Chb(
    private val alphaStart: Double = 0.4,
    private val alphaFloor: Double = 0.06,
    private val alphaStep: Double = 1e-6,
    private val conflictReward: Double = 1.0,
    private val assignReward: Double = 0.9,
) : VariableSelector {

    override fun fresh() = Chb(alphaStart, alphaFloor, alphaStep, conflictReward, assignReward)

    internal fun configKey(): Any = listOf(
        "Chb",
        alphaStart.toBits(),
        alphaFloor.toBits(),
        alphaStep.toBits(),
        conflictReward.toBits(),
        assignReward.toBits(),
    )

    init {
        require(alphaStart in alphaFloor..1.0) { "CHB alphaStart must be in alphaFloor..1.0, got $alphaStart" }
        require(alphaFloor in 0.0..1.0) { "CHB alphaFloor must be in 0.0..1.0, got $alphaFloor" }
        require(alphaStep >= 0.0) { "CHB alphaStep must be >= 0, got $alphaStep" }
    }

    private var alpha: Double = alphaStart
    private var conflicts: Long = 0

    private var tier: DecisionHeap? = null
    private var numBoolCached: Int = 0
    private var numIntCached: Int = 0
    private var lastConflict: LongArray = emptyLongArray()

    override val tracksUnassign: Boolean get() = true

    private fun tierFor(session: PropagationSession): DecisionHeap {
        val numBool = session.problem.numBoolVars
        val numInt = session.problem.numIntVars
        tier?.let { if (numBoolCached == numBool && numIntCached == numInt) return it }
        lastConflict = LongArray(numBool + numInt)
        numBoolCached = numBool
        numIntCached = numInt
        return DecisionHeap.full(session.branchingState, 0, numBool, numInt).also { tier = it }
    }

    // The chosen variable stays in the heap, so calling `pick` without committing is idempotent.
    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val tier = tierFor(session)
        tier.adopt(session.branchingState)
        return tier.pick(session.branchingState, keepBooleans = true)
    }

    override fun onUnassign(varRef: VarRef) {
        tier?.offer(varRef)
    }

    internal fun onUnassignBool(varId: Int) {
        tier?.offerBool(varId)
    }

    internal fun onUnassignInt(varId: Int) {
        tier?.offerInt(varId)
    }

    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) =
        onConflict(varRef, BranchingConflict(unsat.conflictBools, unsat.conflictInts))

    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
        val tier = tier ?: return
        conflicts++
        conflict.forEachImplicated(
            varRef,
            onBool = { rewardConflict(tier, tier.slotOfBool(it)) },
            onInt = { rewardConflict(tier, tier.slotOfInt(it)) },
        )
        if (alpha > alphaFloor) alpha = (alpha - alphaStep).coerceAtLeast(alphaFloor)
    }

    override fun onPropagation(implied: PropagationResult.Implied) {
        val tier = tier ?: return
        implied.forEachBool { id, _ -> rewardAssignment(tier, tier.slotOfBool(id)) }
        implied.forEachInt { id, _ -> rewardAssignment(tier, tier.slotOfInt(id)) }
    }

    override fun onCommit(varRef: VarRef) {
        val tier = tier ?: return
        when (varRef) {
            is VarRef.Bool -> rewardAssignment(tier, tier.slotOfBool(varRef.varId))
            is VarRef.IntVar -> rewardAssignment(tier, tier.slotOfInt(varRef.varId))
        }
    }

    private fun rewardConflict(tier: DecisionHeap, slot: Int) {
        if (slot < 0) return
        lastConflict[slot] = conflicts
        reward(tier, slot, conflictReward)
    }

    private fun rewardAssignment(tier: DecisionHeap, slot: Int) {
        if (slot < 0) return
        val recency = (conflicts - lastConflict[slot] + 1).toDouble()
        reward(tier, slot, assignReward / recency)
    }

    private fun reward(tier: DecisionHeap, slot: Int, reward: Double) {
        tier.heap.updateKey(slot, (1.0 - alpha) * tier.heap.keyOf(slot) + alpha * reward)
    }
}
