package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi

/** Explicit continuation selected after a resumable run returns a model. */
sealed interface SearchModelContinuation {
    /** Continue from the nearest unexplored shared frame. */
    data object Chronological : SearchModelContinuation

    /** Return to the post-seed root and let model-owning components exclude the consumed model. */
    data object BlockAtRoot : SearchModelContinuation
}

/** Selects what a shared traversal does with each feasible complete model. */
interface SearchModelPolicy {
    /** Decide whether [model] is reported or blocked and followed by more traversal. */
    fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition

    /** Surface every feasible model, the satisfaction and enumeration behavior. */
    data object SurfaceAll : SearchModelPolicy {
        override fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition =
            SearchModelDisposition.Surface
    }
}

/** Typed model disposition selected by [SearchModelPolicy]. */
sealed interface SearchModelDisposition {
    /** Retain this model and its trail, then retry the policy on the next [SearchRun.next] call. */
    data object Pause : SearchModelDisposition

    /** Return this model from [SearchRun.next]. */
    data object Surface : SearchModelDisposition

    /** Exclude this model according to [SearchModelContinuation] and keep traversing. */
    data object Continue : SearchModelDisposition

    /** Stop without excluding a model whose feasibility or required proof remains unresolved. */
    data object Indeterminate : SearchModelDisposition

    /**
     * Retain this leaf for one retry after traversal exhausts, without excluding its region.
     *
     * @property surface Report the current model before continuing chronological traversal.
     */
    data class Retry(val surface: Boolean = false) : SearchModelDisposition

    /**
     * Leave this model unresolved and keep traversing by chronological backtracking. Nothing is learned from it,
     * so no nogood that rests on the unresolved check can reach another arm as a proved conflict; the caller keeps
     * its own record that the run can no longer prove exhaustion.
     */
    data object Skip : SearchModelDisposition
}

/** Selects whether a shared run expands the current node. */
interface SearchNodePolicy {
    /** Decide whether the current partial assignment is expanded, pruned, or indeterminate. */
    fun beforeBranch(context: SearchContext): SearchNodeDisposition

    /** Expand every CP/theory-consistent node, the satisfaction behavior. */
    data object ExpandAll : SearchNodePolicy {
        override fun beforeBranch(context: SearchContext): SearchNodeDisposition = SearchNodeDisposition.Expand
    }
}

/** Typed node disposition selected by [SearchNodePolicy]. */
sealed interface SearchNodeDisposition {
    /** Continue selecting a branch at this node. */
    data object Expand : SearchNodeDisposition

    /** Refute this node and resume through the shared frame stack. */
    data object Prune : SearchNodeDisposition

    /** Learn a native consequence and resume from its asserting backjump level. */
    data class Backjump(
        /** The learned consequence to assert after retracting. */
        val consequence: SearchLearnedConflict,
    ) : SearchNodeDisposition

    /** The node cannot be decided under the active limits. */
    data object Indeterminate : SearchNodeDisposition

    /** Return control to a resumable caller before branching; the next [SearchRun.next] resumes at this node. */
    data object Pause : SearchNodeDisposition
}

/**
 * Owns mode-specific work at resumable traversal boundaries, such as root bounds, portfolio exchange and
 * cooperative slice pauses, exposing only a typed outcome to the shared engine.
 */
interface SearchRunLifecycle {
    /** Called once before the first branch of a run. */
    fun onStart(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Continue

    /** Called on [SearchRun.next] entry after retained propagation, unless a leaf check is pending. */
    fun onResume(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Continue

    /** Called after the session has returned to root during a restart. */
    fun onRestart(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Continue

    /** Called after a consumed model was excluded at root. */
    fun onModelBlocked(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Continue

    /** Classify a cancellation poll. */
    fun onCancellation(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Indeterminate

    /** Satisfaction lifecycle with no boundary work. */
    data object None : SearchRunLifecycle
}

/** Typed control result returned from a [SearchRunLifecycle] boundary. */
sealed interface SearchRunDisposition {
    /** Continue the current traversal. */
    data object Continue : SearchRunDisposition

    /** The mode proved the remaining search space empty. */
    data object Exhausted : SearchRunDisposition

    /** Preserve the current stack and return control to a resumable caller. */
    data object Pause : SearchRunDisposition

    /** The mode cannot continue to an exact verdict. */
    data object Indeterminate : SearchRunDisposition
}

// Mode-specific wiring for one SearchRun; the session owns traversal.
@InternalKlauseApi
interface SearchTraversalPolicy {
    val solveParams: SearchSolveParams

    // Boolean branching precedes component-local splits.
    val booleanBranching: BooleanBranching

    val branchSelection: SearchBranchSelection get() = SearchBranchSelection.Default

    val decisionBudget: SearchDecisionBudget

    val observer: SearchRunObserver

    val modelContinuation: SearchModelContinuation

    val modelPolicy: SearchModelPolicy

    val nodePolicy: SearchNodePolicy

    val pauseBeforeDecision: () -> Boolean get() = { false }

    val restartBeforeBranch: () -> Boolean get() = { false }

    val lifecycle: SearchRunLifecycle

    val candidateHints: SearchCandidateHints get() = SearchCandidateHints.None
}

/** Restart policy owned by the shared search engine. */
interface SearchRestartPolicy {
    /** Start a fresh traversal run. */
    fun beginRun() {}

    /** Record one learned conflict before its asserting consequence is applied. */
    fun recordConflict(lbd: Int, trailSize: Int) {}

    /** True when the current run should return to the shared root. */
    fun shouldRestart(decisionsThisRun: Long): Boolean

    /** Consume the restart after the engine has returned every component to its root. */
    fun onRestart() {}

    /** Notify the policy that a complete feasible model was found. */
    fun onSolution() {}
}

/** Simple restart schedules owned by the shared search engine. */
sealed interface SearchRestart : SearchRestartPolicy {
    /** Do not restart the current search. */
    data object Never : SearchRestart {
        override fun shouldRestart(decisionsThisRun: Long): Boolean = false
    }

    /** Restart after each [decisions] shared decisions. */
    data class Every(val decisions: Long) : SearchRestart {
        init {
            require(decisions > 0) { "restart interval must be positive" }
        }

        override fun shouldRestart(decisionsThisRun: Long): Boolean = decisionsThisRun >= decisions
    }
}
