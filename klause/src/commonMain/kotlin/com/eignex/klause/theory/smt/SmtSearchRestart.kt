package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.EmaSearchRestart
import com.eignex.klause.solver.search.LubySearchRestart
import com.eignex.klause.solver.search.SearchRestartPolicy

// Composes conflict-driven EMA restarts with a Luby decision schedule and a clause-growth trigger
// so low-conflict runs (such as lazy bit-vector leaf checks emitting clauses without CDCL
// conflicts) still restart to propagate new lemmas at root and reclaim retired learned clauses.
internal class SmtSearchRestart(
    decisionBase: Long = SmtTuning.LOW_CONFLICT_RESTART_DECISIONS,
    private val clauseGrowthLimit: Int = SmtTuning.LEARNED_CLAUSE_LIMIT,
    private val clauseCount: () -> Int,
) : SearchRestartPolicy {
    private val ema = EmaSearchRestart()
    private val decisionSchedule = LubySearchRestart(decisionBase)
    private var clausesAtRunStart = 0
    private var decisionTriggered = false

    override fun beginRun() {
        ema.beginRun()
        decisionSchedule.beginRun()
        clausesAtRunStart = clauseCount()
        decisionTriggered = false
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        ema.recordConflict(lbd, trailSize)
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean {
        if (ema.shouldRestart(decisionsThisRun)) {
            decisionTriggered = false
            return true
        }
        if (clauseGrowthLimit > 0 && clauseCount() - clausesAtRunStart >= clauseGrowthLimit) {
            decisionTriggered = false
            return true
        }
        val byDecisions = decisionSchedule.shouldRestart(decisionsThisRun)
        decisionTriggered = byDecisions
        return byDecisions
    }

    override fun onRestart() {
        ema.onRestart()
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
