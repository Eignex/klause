package com.eignex.klause.solver.search

/** Charges successful shared decisions to an optional solve-wide allowance. */
fun interface SearchDecisionBudget {
    /** Record one decision and return whether traversal may continue. */
    fun consume(): Boolean

    /** No additional solve-wide decision limit. */
    data object Unlimited : SearchDecisionBudget {
        override fun consume(): Boolean = true
    }
}

/** Observes shared traversal lifecycle events without owning its trail. */
interface SearchRunObserver {
    /** A shared decision was accepted at [decisionLevel]. */
    fun onCommit(decision: SearchDecision, decisionLevel: Int) {}

    /** A branch assertion or candidate leaf was refuted. */
    fun onConflict(decision: SearchDecision?) {}

    /** A node policy supplied an asserting learned consequence. */
    fun onLearnedNodeBackjump() {}

    /** A component produced a learned consequence, before the runner retracts to its asserting level. */
    fun onLearnedConflict(conflict: SearchLearnedConflict) {}

    /** The runner returned the session to root after [decisions] decisions in the completed run. */
    fun onRestart(decisions: Long) {}

    /** The session assembled a complete model. */
    fun onModel(model: AssembledSearchModel) {}

    /** No-op lifecycle observer. */
    data object None : SearchRunObserver
}

/** Opt-in observation of branch attempts. */
interface SearchBranchAttemptObserver : SearchRunObserver {
    /** A tightening alternative is entering its assertion, including alternatives that conflict immediately. */
    fun onAttempt(decision: SearchDecision, context: SearchContext)
}
