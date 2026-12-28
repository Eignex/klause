package com.eignex.klause.solver.search

internal enum class BooleanRegionResult { Witness, Refuted, AssumptionConflict }

// A learned clause covers the rejected side of a Boolean choice. The trail and its
// asserting clauses therefore hold the frontier without a second stack of siblings.
internal interface BooleanRegionState {
    val assumptions: IntArray
    val currentLevel: Int
    fun chargeDecision()
    fun propagate(): Boolean
    fun learnConflict(): Boolean
    fun witnessed(): Boolean
    fun restartDue(): Boolean
    fun restartAtRoot()
    fun truth(literal: Int): Int
    fun recordAssumptionConflict(literal: Int)
    fun chooseLiteral(): Int
    fun enter(literal: Int, implied: Boolean)

    companion object {
        const val TRUTH_UNASSIGNED: Int = -1
        const val TRUTH_FALSE: Int = 0
        const val TRUTH_TRUE: Int = 1
        const val NO_LITERAL: Int = -1
    }
}

internal interface BooleanRegionChecks {
    fun checkPrefix(): Iterator<Boolean?>?
    fun learnRefutation(): Boolean
}

internal class BooleanRegionSearch(
    private val state: BooleanRegionState,
    private val assumptionsOnly: Boolean = false,
    private val checks: BooleanRegionChecks? = null,
) : SearchEngine<BooleanRegionResult>() {
    private var partial: Iterator<Boolean?>? = null
    private var prefixConflict = false
    private var decision = 0

    override fun admit(): SearchStep = SearchStep.Select

    override fun evaluate(): SearchStep {
        if (partial == null) {
            state.chargeDecision()
            prefixConflict = false
            if (!state.propagate()) return SearchStep.Refuted
            partial = checks?.checkPrefix()
        }
        partial?.let {
            val consistent = it.next() ?: return SearchStep.Unresolved
            partial = null
            if (!consistent) {
                prefixConflict = true
                return SearchStep.Refuted
            }
        }
        val assumptionCount = state.assumptions.size
        if (state.currentLevel >= assumptionCount) {
            if (assumptionsOnly || state.witnessed()) return SearchStep.Candidate
            if (state.currentLevel > assumptionCount && state.restartDue()) return SearchStep.Restart
        } else {
            while (state.currentLevel < assumptionCount) {
                state.chargeDecision()
                decision = state.assumptions[state.currentLevel]
                when (state.truth(decision)) {
                    // A level per assumption preserves core indices even for implied literals.
                    BooleanRegionState.TRUTH_TRUE -> state.enter(decision, implied = true)
                    BooleanRegionState.TRUTH_FALSE -> {
                        state.recordAssumptionConflict(decision)
                        return emit(BooleanRegionResult.AssumptionConflict)
                    }
                    else -> return SearchStep.Split
                }
            }
            if (assumptionsOnly || state.witnessed()) return SearchStep.Candidate
        }
        decision = state.chooseLiteral()
        if (decision == BooleanRegionState.NO_LITERAL) return SearchStep.Candidate
        state.chargeDecision()
        return SearchStep.Split
    }

    override fun split(): SearchStep {
        state.enter(decision, implied = false)
        return SearchStep.Next
    }

    override fun accept(): SearchStep = emit(BooleanRegionResult.Witness)

    override fun refuted(): SearchStep {
        val learned = if (prefixConflict) checkNotNull(checks).learnRefutation() else state.learnConflict()
        return if (learned) SearchStep.Next else SearchStep.Exhausted
    }

    override fun restart(): SearchStep {
        state.restartAtRoot()
        return afterNode()
    }

    override fun afterNode(): SearchStep = if (checks == null) SearchStep.Next else SearchStep.Pause

    override fun unresolved(): SearchStep = SearchStep.Pause

    override fun exhausted(): BooleanRegionResult = BooleanRegionResult.Refuted

    override fun pause(): BooleanRegionResult? = null
}
