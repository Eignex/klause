package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.EmaSearchRestart
import com.eignex.klause.solver.search.LubySearchRestart
import com.eignex.klause.solver.search.SearchRestartPolicy

// Composes conflict-driven EMA restarts with a low-conflict Luby decision schedule and a
// clause-growth trigger so low-conflict runs (such as lazy bit-vector leaf checks emitting clauses
// or sparse CDCL conflicts across thousands of decisions) still restart to propagate new lemmas at
// root and reclaim retired learned clauses, without replaying an unchanged conflict-free prefix or
// interrupting conflict-heavy runs once EMA has warmed up.
internal class SmtSearchRestart(
    private val decisionBase: Long = SmtTuning.LOW_CONFLICT_RESTART_DECISIONS,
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
    private var completedRunDecisions = 0L
    private var lastDecisionsThisRun = 0L
    private var decisionsAtLastConflict = 0L
    private var decisionTriggered = false

    override fun beginRun() {
        ema.beginRun()
        decisionSchedule.beginRun()
        clausesAtRunStart = clauseCount()
        conflictsThisRun = 0L
        lastDecisionsThisRun = 0L
        decisionsAtLastConflict = 0L
        decisionTriggered = false
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        conflictsThisRun++
        decisionsAtLastConflict = lastDecisionsThisRun
        ema.recordConflict(lbd, trailSize)
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean {
        lastDecisionsThisRun = decisionsThisRun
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
        // Defer conflict-bearing runs to EMA when it is active on this run, or when EMA has warmed
        // up on a solve whose conflict rate reaches per-run EMA warmup within one Luby base window
        // and conflicts have not stalled for a full base window. Low-conflict runs and
        // zero-conflict lemma runs stay on the Luby decision schedule.
        if (conflictsThisRun > 0L && shouldDeferToEma(decisionsThisRun)) {
            decisionTriggered = false
            return false
        }
        val byDecisions = decisionSchedule.shouldRestart(decisionsThisRun)
        decisionTriggered = byDecisions
        return byDecisions
    }

    private fun shouldDeferToEma(decisionsThisRun: Long): Boolean {
        if (ema.activeThisRun) return true
        if (!ema.warmedUp) return false
        if (decisionsThisRun - decisionsAtLastConflict >= decisionBase) return false
        val totalDecisions = completedRunDecisions + decisionsThisRun
        return totalDecisions.toDouble() * ema.warmupConflicts <=
            ema.conflictCount.toDouble() * decisionBase.toDouble()
    }

    override fun onRestart() {
        completedRunDecisions += lastDecisionsThisRun
        ema.onRestart()
        conflictsThisRun = 0L
        lastDecisionsThisRun = 0L
        decisionsAtLastConflict = 0L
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
