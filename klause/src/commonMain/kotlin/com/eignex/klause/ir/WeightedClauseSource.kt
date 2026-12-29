package com.eignex.klause.ir

/** A Boolean source with hard constraints and nonnegative costs for violated clauses. */
class WeightedClauseSource internal constructor(
    /** The hard constraints in source coordinates. */
    val problem: Problem,
    /** Number of variables in the original document. */
    val numOriginalBoolVars: Int,
    internal val softLiterals: Array<IntArray>,
    internal val softWeights: LongArray,
    /** Source cost incurred by every assignment. */
    val fixedCost: Long,
    internal val coalesced: Boolean = false,
) : SourceSemanticsOwner {
    /** Number of nonempty source clauses that carry a penalty. */
    val numSoftClauses: Int get() = softWeights.size

    /** Effective interpretation captured by the hard model. */
    override val semantics: EffectiveSourceSemantics get() = problem.semantics
}
