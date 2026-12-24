package com.eignex.klause.solver.open

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.util.ExecutionControl

/** Which Boolean branching a complete open-model traversal uses. */
enum class OpenBranching(
    /** Identifier accepted by the `open-branching` engine param. */
    val id: String,
) {
    /** Static source order, false before true. */
    SourceOrder("source-order"),

    /** Conflict-activity order over the shared session. */
    Activity("activity"),

    /** Select branching from the complete traversal and its opening. */
    Automatic("auto"),
    ;

    /** Resolution from the identifier the engine param carries. */
    companion object {
        /** The branching named [id], or null when no branching carries that name. */
        fun of(id: String): OpenBranching? = entries.firstOrNull { it.id == id }
    }
}

/** Cooperative limits shared by complete open-model theories. */
data class TheoryParams(
    /** Maximum theory-check allowance; this is not a complete leaf count. */
    val maxLeaves: Long = Long.MAX_VALUE,
    /** Solve-wide deterministic open-theory work allowance, covering the traversal. */
    val openWorkLimit: Long = Long.MAX_VALUE,
    /** Maximum committed shared decisions, independent of open-theory work accounting. */
    val maxDecisions: Long = Long.MAX_VALUE,
    /** Explicit shared-decision restart cadence, or null to use the traversal's default. */
    val sharedRestart: Long? = null,
    /** Retained shared learned-clause cap within each feasibility traversal, or null for no cap. */
    val maxLearnedClauses: Int? = null,
    /** LBD at or below which a learned clause is retained across reductions. */
    val lbdGlue: Int = 2,
    /**
     * Boolean branching for each feasibility traversal.
     *
     * [OpenBranching.Automatic] selects activity for a complete mixed worker with one default point owner.
     * A complete pure-real worker in the default single-lane feasibility portfolio can switch from source order
     * to activity at the first restart and restart on a Luby schedule thereafter. Other automatic openings use
     * source order. The theory decides the arithmetic residual at a leaf.
     */
    val openBranching: OpenBranching = OpenBranching.Automatic,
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
    /** Enable checked cuts in numerical frontier traversal and open linear integer feasibility. */
    val sourceCuts: Boolean = true,
    /** Schedule touched linear rows and deliver explained interval consequences before numerical checks. */
    val openLinearIncremental: Boolean = true,
) {
    init {
        require(sourceLpWorkLimit >= 0 && sourceLpAllocationLimit >= 0 && sourceLpOperations >= 0)
        require(maxFlips >= 0) { "heuristic proposal cap must not be negative" }
        require(maxInstructions == null || maxInstructions >= 0) { "heuristic instruction cap must not be negative" }
        require(alnsIterations >= 0) { "ALNS iteration cap must not be negative" }
        require(maxDecisions >= 0) { "maximum decisions must not be negative" }
        require(sharedRestart == null || sharedRestart > 0) { "shared restart must be positive" }
        require(maxLearnedClauses == null || maxLearnedClauses >= 0) { "learned clause cap must not be negative" }
        require(lbdGlue >= 0) { "glue threshold must not be negative" }
    }
}
