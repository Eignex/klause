package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.EmaSearchRestart
import com.eignex.klause.solver.search.LubySearchRestart
import com.eignex.klause.solver.search.SearchRestartPolicy

// Composes conflict-driven EMA restarts with a low-conflict Luby decision schedule and a
// clause-growth trigger so low-conflict runs (such as lazy bit-vector leaf checks emitting clauses
// or sparse CDCL conflicts across thousands of decisions) still restart to propagate new lemmas at
// root and reclaim retired learned clauses, without replaying an unchanged conflict-free prefix or
// interrupting conflict-heavy runs once EMA is active on the current run.
internal class SmtSearchRestart(
    decisionBase: Long = SmtTuning.LOW_CONFLICT_RESTART_DECISIONS,
    private val clauseGrowthLimit: Int = SmtTuning.LEARNED_CLAUSE_LIMIT,
    private val ema: EmaSearchRestart = EmaSearchRestart(),
    private val clauseCount: ClauseCount,
) : SearchRestartPolicy {
    // Restart checks read the count at every decision. Keep the result unboxed.
    fun interface ClauseCount {
        operator fun invoke(): Int
    }

    private val decisionSchedule = LubySearchRestart(decisionBase)
    private var clausesAtRunStart = 0
    private var conflictsThisRun = 0L
    private var decisionTriggered = false

    override fun beginRun() {
        ema.beginRun()
        decisionSchedule.beginRun()
        clausesAtRunStart = clauseCount()
        conflictsThisRun = 0L
        decisionTriggered = false
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        conflictsThisRun++
        ema.recordConflict(lbd, trailSize)
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean {
        if (ema.shouldRestart(decisionsThisRun)) {
            decisionTriggered = false
            return true
        }
        val clauseGrowth = clauseCount() - clausesAtRunStart
        if (clauseGrowthLimit > 0 && clauseGrowth >= clauseGrowthLimit) {
            decisionTriggered = false
            return true
        }
        // A conflict-free run with no new clauses or lemmas would only replay the same prefix.
        if (conflictsThisRun == 0L && clauseGrowth <= 0) {
            decisionTriggered = false
            return false
        }
        // Defer to EMA once it is active on this run so Luby decision restarts do not override
        // low-LBD streaks or trail blocking. Runs still below EMA's per-run conflict warmup (and
        // zero-conflict runs that exposed new lemmas) stay on Luby so sparse conflicts do not
        // trap the search between restarts.
        if (conflictsThisRun > 0L && ema.activeThisRun) {
            decisionTriggered = false
            return false
        }
        val byDecisions = decisionSchedule.shouldRestart(decisionsThisRun)
        decisionTriggered = byDecisions
        return byDecisions
    }

    override fun onRestart() {
        ema.onRestart()
        conflictsThisRun = 0L
        if (decisionTriggered) {
            decisionSchedule.onRestart()
            decisionTriggered = false
        }
    }

    override fun onSolution() {
        ema.onSolution()
        decisionTriggered = false
    }
}
