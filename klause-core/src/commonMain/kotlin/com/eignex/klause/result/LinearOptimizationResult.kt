package com.eignex.klause.result

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceResultEvidence
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction

/** Exact source linear authority, with incumbent and bound retained independently of completion. */
class LinearOptimizationResult @InternalKlauseApi constructor(
    /** Original source revision, restrictions, objective identity and direction. */
    val scope: SourceScope,
    /** Checked complete claim, absent when required coverage or certification is incomplete. */
    val terminal: SourceEvidence?,
    /** Independently checked global objective bound, absent for branch-only evidence. */
    val bound: SourceEvidence?,
    /** Best accepted source witness; it may differ from an approach or recession base. */
    val incumbent: Sample?,
    /** Exact objective at [incumbent], in the original source direction. */
    val value: BigFraction?,
    /** Completion or interruption reason, separate from the mathematical claim. */
    val reason: TerminationReason,
    /** Cumulative traversal and numerical diagnostics. */
    val stats: SolveStats,
    /** Interpretation of the producing source context, independent of claim authority. */
    val semantics: EffectiveSourceSemantics? = null,
    /** The checked incumbent and [bound] satisfy the declared gap without an exact terminal claim. */
    val gapClosed: Boolean = false,
) {
    /** Inspectable original-source derivations, including retained partial witness and bound data. */
    val evidence: SourceResultEvidence = SourceResultEvidence(scope, buildList {
        incumbent?.let { add(SourceEvidence(scope, SourceClaim.Witness(it), SourceDerivation.SourceWitness)) }
        bound?.let(::add)
        terminal?.let(::add)
    })
}
