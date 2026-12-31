package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

/** A Boolean source with hard constraints and nonnegative costs for violated clauses. */
class WeightedClauseSource @InternalKlauseApi constructor(
    /** The hard constraints in source coordinates. */
    val problem: Problem,
    /** Number of variables in the original document. */
    val numOriginalBoolVars: Int,
    @InternalKlauseApi
    val softLiterals: Array<IntArray>,
    @InternalKlauseApi
    val softWeights: LongArray,
    /** Source cost incurred by every assignment. */
    val fixedCost: Long,
    @InternalKlauseApi
    val coalesced: Boolean = false,
) : SourceSemanticsOwner {
    init {
        require(numOriginalBoolVars in 0..Lit.MAX_BOOL_VARS) {
            "numOriginalBoolVars $numOriginalBoolVars must be in [0, ${Lit.MAX_BOOL_VARS}]"
        }
        require(softLiterals.size == softWeights.size) {
            "soft clause count ${softLiterals.size} != weight count ${softWeights.size}"
        }
        require(fixedCost >= 0L) {
            "weighted clause fixed cost must be non-negative: $fixedCost"
        }
    }

    /** Number of nonempty source clauses that carry a penalty. */
    val numSoftClauses: Int get() = softWeights.size

    /** Effective interpretation captured by the hard model. */
    override val semantics: EffectiveSourceSemantics get() = problem.semantics
}
