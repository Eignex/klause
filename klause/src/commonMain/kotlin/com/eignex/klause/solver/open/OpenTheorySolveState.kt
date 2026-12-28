package com.eignex.klause.solver.open

import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.stats.OpenHintUsageStats
import com.eignex.klause.stats.OpenTheoryClauseStats
import com.eignex.klause.stats.OpenTheoryWorkSink
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.klause.stats.SolveStats
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult

// Shared by every feasibility round of one open optimization.
internal class OpenTheorySolveState(private val params: TheoryParams) {
    val work = OpenTheoryWorkSink(params.openWorkLimit)
    val smt = SmtStatsSink()
    private val maxDecisions = params.maxDecisions
    val decisionBudget = params.nodeBudget?.let { budget ->
        SearchDecisionBudget {
            val available = !budget.allowance.exhausted()
            // A concurrent stop cannot erase the charge for this committed decision.
            budget.allowance.spend()
            available
        }
    } ?: SearchDecisionBudget.Unlimited
    var clauses = OpenTheoryClauseStats()
        private set
    private var capturedGlue = 0L
    private var capturedRootFixed = 0

    val hints: OpenHintUsageStats get() = smt.hintUsage.snapshot()

    // The work so far on top of base, counting the clauses and progress of a session that is still running.
    fun stats(live: SearchSession?, base: SolveStats = SolveStats.EMPTY): SolveStats = base.copy(
        openTheory = work.snapshot(),
        smt = smt.snapshot(),
        openTheoryClauses = live?.let { clauses.mergedWith(it.learnedClauseStats()) } ?: clauses,
        openHints = hints,
        search = progress(live),
    )

    fun remainingDecisions(): Long {
        val workStats = work.snapshot()
        val committed = workStats.openBoolDecisions + workStats.openIntDecisions + workStats.openTheoryDecisions
        return minOf(
            (maxDecisions - committed).coerceAtLeast(0),
            params.nodeBudget?.allowance?.decisionsLeft() ?: Long.MAX_VALUE,
        )
    }

    fun capture(session: SearchSession?) {
        session ?: return
        clauses = clauses.mergedWith(session.learnedClauseStats())
        capturedGlue += session.glueClauseCount
        capturedRootFixed = maxOf(capturedRootFixed, session.rootFixedCount)
    }

    // Counted in the units a backtrack search reports, so the portfolio credits both routes' progress alike.
    fun progress(live: SearchSession?): SearchStats = SearchStats(
        rootFixed = MaxResult(maxOf(capturedRootFixed, live?.rootFixedCount ?: 0).toDouble()),
        glueClauses = SumResult((capturedGlue + (live?.glueClauseCount ?: 0L)).toDouble()),
    )
}
