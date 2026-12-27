package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IndexedMaxHeap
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

    // Combined index space: bools first, then ints offset by numBool.
    private var heap: IndexedMaxHeap? = null
    private var lastSession: PropagationSession? = null
    private var lastConflict: LongArray = emptyLongArray()
    private var numBoolCached: Int = 0
    private var numIntCached: Int = 0

    override val tracksUnassign: Boolean get() = true

    private fun ensureSized(session: PropagationSession, numBool: Int, numInt: Int) {
        if (heap != null && numBoolCached == numBool && numIntCached == numInt) return
        val n = numBool + numInt
        heap = IndexedMaxHeap.fullWithZeroKeys(n)
        lastSession = session
        lastConflict = LongArray(n)
        numBoolCached = numBool
        numIntCached = numInt
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val problem = session.problem
        ensureSized(session, problem.numBoolVars, problem.numIntVars)
        val h = requireNotNull(heap)
        if (session !== lastSession) {
            lastSession = session
            restoreAllHeapIds(h, numBoolCached + numIntCached)
        }
        // Assigned variables are dropped and restored by `onUnassign` on backtrack. Only the chosen
        // variable is restored so calling `pick` without committing stays idempotent and partial int
        // narrowings remain in the heap.
        while (true) {
            while (h.size > 0) {
                val id = h.extractMax()
                if (id < numBoolCached) {
                    if (session.needsBoolDecision(id)) {
                        h.restore(id)
                        return VarRef.Bool(id)
                    }
                } else {
                    val intId = id - numBoolCached
                    if (session.needsIntDecision(intId)) {
                        h.restore(id)
                        return VarRef.IntVar(intId)
                    }
                }
            }
            var refilled = false
            for (v in 0 until numBoolCached) {
                if (session.needsBoolDecision(v) && !h.contains(v)) {
                    h.restore(v)
                    refilled = true
                }
            }
            for (v in 0 until numIntCached) {
                val id = numBoolCached + v
                if (session.needsIntDecision(v) && !h.contains(id)) {
                    h.restore(id)
                    refilled = true
                }
            }
            if (!refilled) return null
        }
    }

    override fun onUnassign(varRef: VarRef) {
        when (varRef) {
            is VarRef.Bool -> onUnassignBool(varRef.varId)
            is VarRef.IntVar -> onUnassignInt(varRef.varId)
        }
    }

    internal fun onUnassignBool(varId: Int) {
        val h = heap ?: return
        val id = idOfBool(varId)
        if (id >= 0 && !h.contains(id)) h.restore(id)
    }

    internal fun onUnassignInt(varId: Int) {
        val h = heap ?: return
        val id = idOfInt(varId)
        if (id >= 0 && !h.contains(id)) h.restore(id)
    }

    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) =
        onConflict(varRef, BranchingConflict(unsat.conflictBools, unsat.conflictInts))

    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
        val h = heap ?: return
        conflicts++
        for (b in conflict.bools) bumpConflict(h, idOfBool(b))
        for (i in conflict.ints) bumpConflict(h, idOfInt(i))
        when (varRef) {
            is VarRef.Bool -> if (varRef.varId !in conflict.bools) bumpConflict(h, idOfBool(varRef.varId))
            is VarRef.IntVar -> if (varRef.varId !in conflict.ints) bumpConflict(h, idOfInt(varRef.varId))
            null -> Unit
        }
        if (alpha > alphaFloor) alpha = (alpha - alphaStep).coerceAtLeast(alphaFloor)
    }

    override fun onPropagation(implied: PropagationResult.Implied) {
        val h = heap ?: return
        implied.forEachBool { id, _ -> if (id < numBoolCached) bumpAssign(h, id) }
        implied.forEachInt { id, _ -> if (id < numIntCached) bumpAssign(h, numBoolCached + id) }
    }

    override fun onCommit(varRef: VarRef) {
        val h = heap ?: return
        when (varRef) {
            is VarRef.Bool -> bumpAssign(h, idOfBool(varRef.varId))
            is VarRef.IntVar -> bumpAssign(h, idOfInt(varRef.varId))
        }
    }

    private fun idOfBool(v: Int): Int = if (v < numBoolCached) v else -1
    private fun idOfInt(v: Int): Int = if (v < numIntCached) numBoolCached + v else -1

    private fun bumpConflict(h: IndexedMaxHeap, id: Int) {
        if (id < 0) return
        lastConflict[id] = conflicts
        updateQ(h, id, conflictReward)
    }

    private fun bumpAssign(h: IndexedMaxHeap, id: Int) {
        if (id < 0) return
        val recency = (conflicts - lastConflict[id] + 1).toDouble()
        updateQ(h, id, assignReward / recency)
    }

    private fun updateQ(h: IndexedMaxHeap, id: Int, reward: Double) {
        h.updateKey(id, (1.0 - alpha) * h.keyOf(id) + alpha * reward)
    }
}
