package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.search.DecisionSlice
import com.eignex.klause.solver.search.SearchClauseExchange
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl

// Advanced a slice at a time, its decision stack, learned clauses and theory state kept between slices.
//
// Setup (preparation, bound closing and the root) runs whole in the first slice: cut short it would decide nothing
// and have to start over. After it a slice ends where [DecisionSlice] says, in `openWork` units. The global token
// passed to each `runSlice` stops it for good. `state` is shared when several runs make up one solve.
internal class ResumableOpenTheory(
    private val engine: OpenTheoryEngine,
    private val params: TheoryParams,
    private val state: OpenTheorySolveState = OpenTheorySolveState(params),
    private val automaticRealLinearScheduling: Boolean = false,
    private val clauseExchange: SearchClauseExchange? = null,
) : AutoCloseable {
    private val slice = DecisionSlice { state.work.spent }
    private var run: OpenTheoryEngine.OpenTheoryRun? = null
    private var verdict: OpenTheoryResult? = null
    private var preparationStats: PresolveStats? = null

    private val pausing = object : SearchNodePolicy {
        override fun beforeBranch(context: SearchContext): SearchNodeDisposition =
            if (slice.pausesBeforeDecision()) SearchNodeDisposition.Pause else SearchNodeDisposition.Expand
    }

    val isDone: Boolean get() = verdict != null

    // In `openWork` units.
    val work: Long get() = state.work.spent

    val session: SearchSession? get() = run?.session

    val stats: SolveStats get() = verdict?.stats ?: state.stats(session, SolveStats(presolve = preparationStats))

    // Advances until a verdict, `global` firing, or the slice ending after `sliceWork` `openWork` units (when
    // non-negative) or `sliceMillis`. Null while the search is paused.
    fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceWork: Long): OpenTheoryResult? {
        verdict?.let { return it }
        slice.begin(global, sliceMillis, sliceWork)
        val current = run ?: when (val begun = begin()) {
            is OpenTheoryStart.Decided -> return decide(begun.result)
            is OpenTheoryStart.Running -> begun.run.also {
                preparationStats = it.preparationStats
                run = it
            }
        }
        val result = current.advance() ?: run {
            current.session.flushClauseExchange()
            return null
        }
        return decide(result)
    }

    private fun begin(): OpenTheoryStart = engine.begin(
        params.copy(cancellation = params.cancellation or slice.stop),
        state,
        pausing,
        automaticRealLinearScheduling,
        clauseExchange,
    )

    private fun decide(result: OpenTheoryResult): OpenTheoryResult {
        verdict = result
        close()
        return result
    }

    override fun close() {
        val current = run ?: return
        try {
            if (verdict == null) state.capture(current.session)
            current.close()
        } finally {
            run = null
        }
    }
}
