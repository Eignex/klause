package com.eignex.klause.solver.search

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.CpBranching
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl

// A session over [components] whose root has been initialized, whatever that answered.
internal fun initializedSession(
    vararg components: SearchComponent,
    maxChecks: Long = Long.MAX_VALUE,
    cancellation: ExecutionControl = ExecutionControl.Never,
    learnedDb: SearchLearnedDbParams = SearchLearnedDbParams(),
    executionControls: SearchExecutionControls = SearchExecutionControlAdapter(cancellation),
): SearchSession = SearchSession(
    components.asList(), maxChecks, cancellation, learnedDb, executionControls = executionControls,
).also { it.initialize() }

// Decides each candidate leaf with [verdict].
internal fun leafCheck(verdict: (SearchContext) -> ComponentCheck): SearchComponent = object : SearchComponent {
    override fun check(context: SearchContext): ComponentCheck = verdict(context)
}

// Answers each shared assertion with [answer] and finds every leaf feasible.
internal fun onAssertion(answer: (SearchDecision, SearchContext) -> ComponentResult): SearchComponent =
    object : SearchComponent {
        override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
            answer(decision, context)
    }

// Branches on the alternatives of [next] until it returns null.
internal fun branchWith(next: (SearchContext) -> List<SearchDecision>?): SearchBrancher = object : SearchBrancher {
    override fun nextBranch(context: SearchContext): List<SearchDecision>? = next(context)
}

internal fun beforeBranch(decide: (SearchContext) -> SearchNodeDisposition): SearchNodePolicy =
    object : SearchNodePolicy {
        override fun beforeBranch(context: SearchContext): SearchNodeDisposition = decide(context)
    }

internal fun decideModels(decide: (AssembledSearchModel) -> SearchModelDisposition): SearchModelPolicy =
    object : SearchModelPolicy {
        override fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition =
            decide(model)
    }

internal val pauseOnCancellation = object : SearchRunLifecycle {
    override fun onCancellation(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Pause
}

// A finite component over [count] unconstrained Booleans that leaves their branching to the session.
internal fun freeBooleans(count: Int) = CpSearchComponent(
    PropagationSession(Problem(count, 0, emptyArray(), emptyArray()).bake()), branching = CpBranching.None,
)

// Prepares in three batches, calling [onBatch] in each, before the component is consistent.
internal fun threeBatchPreparation(onBatch: () -> Unit): PreparingSearchComponent = object : PreparingSearchComponent {
    override fun prepareInitialization(context: SearchContext): Iterator<ComponentResult?> = sequence {
        repeat(3) {
            onBatch()
            yield(null)
        }
        yield(ComponentResult.Consistent)
    }.iterator()
}
