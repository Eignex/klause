package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.EmaSearchRestart
import com.eignex.klause.solver.search.LubySearchRestart
import com.eignex.klause.solver.search.SearchRestartPolicy

// Composes conflict-driven EMA restarts with a low-conflict Luby decision schedule and a
// clause-growth trigger so low-conflict runs (such as lazy bit-vector leaf checks emitting clauses
// without CDCL conflicts) still restart to propagate new lemmas at root and reclaim retired learned
// clauses, without replaying an unchanged conflict-free prefix or interrupting conflict-heavy runs
// once EMA has warmed up.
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
    private var totalConflicts = 0L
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
        totalConflicts++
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
        // Once conflict-driven EMA has warmed up, defer conflict-bearing runs to EMA so Luby
        // decision restarts do not override low-LBD streaks, trail blocking, or EMA's minimum
        // conflict interval. Zero-conflict runs that exposed new lemmas still use Luby.
        if (conflictsThisRun > 0L && totalConflicts >= ema.warmupConflicts) {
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
