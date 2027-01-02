package com.eignex.klause.solver.open

import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl

/** Cooperative limits shared by complete open-model theories. */
data class TheoryParams(
    /** Maximum theory-check allowance; this is not a complete leaf count. */
    val maxLeaves: Long = Long.MAX_VALUE,
    /** Solve-wide deterministic open-theory work allowance, covering the traversal. */
    val openWorkLimit: Long = Long.MAX_VALUE,
    /** Maximum committed shared decisions, independent of open-theory work accounting. */
    val maxDecisions: Long = Long.MAX_VALUE,
    /** Wall-clock timeout token, kept separate from external cancellation for result reporting. */
    val timeout: ExecutionControl = ExecutionControl.Never,
    /** Cooperative cancellation token. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
    /** Solve-wide allowance shared by committed open decisions and heuristic moves, or null for none. */
    val nodeBudget: NodeBudget? = null,
    /** Destroy/repair proposal cap for an explicit open ALNS invocation; the maximum leaves it unlimited. */
    val alnsIterations: Int = Int.MAX_VALUE,
    /** Seed for exact-coordinate heuristic proposals. */
    val randomSeed: Long = 0,
    /** Solve-wide heuristic proposal cap. */
    val maxFlips: Long = Long.MAX_VALUE,
    /** Solve-wide heuristic instruction cap, including completion work. */
    val maxInstructions: Long? = null,
    /** Caller ceiling on cumulative source LP work, or [Long.MAX_VALUE] for no ceiling. */
    val sourceLpWorkLimit: Long = Long.MAX_VALUE,
    /** Caller ceiling on cumulative modeled source LP allocation in bytes, or [Long.MAX_VALUE] for no ceiling. */
    val sourceLpAllocationLimit: Long = Long.MAX_VALUE,
    /** Optional source LP operation ceiling, independent of cumulative numerical work. */
    val sourceLpOperations: Int = Int.MAX_VALUE,
    /** Call-scoped variable pins enforced by session-backed source routes. */
    val assumptions: Assumptions = Assumptions.None,
) {
    init {
        require(sourceLpWorkLimit >= 0 && sourceLpAllocationLimit >= 0 && sourceLpOperations >= 0)
        require(maxFlips >= 0) { "heuristic proposal cap must not be negative" }
        require(maxInstructions == null || maxInstructions >= 0) { "heuristic instruction cap must not be negative" }
        require(alnsIterations >= 0) { "ALNS iteration cap must not be negative" }
        require(maxDecisions >= 0) { "maximum decisions must not be negative" }
    }
}
