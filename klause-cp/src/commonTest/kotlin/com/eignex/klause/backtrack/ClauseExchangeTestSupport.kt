package com.eignex.klause.backtrack

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision

internal fun onSearchStart(action: (PropagationSession) -> Unit) = object : ClauseExchange {
    override fun onRestart(session: PropagationSession) = Unit
    override fun onSearchStart(session: PropagationSession) = action(session)
}

internal fun equalPair() =
    intProblem(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0), IntDomain(0, 3), IntDomain(0, 3))

internal class AttemptUpperBounds(private val variable: Int) : SearchBranchAttemptObserver {
    private var session: PropagationSession? = null
    val exchange = onSearchStart { session = it }
    val bounds = ArrayList<Long?>()

    override fun onAttempt(decision: SearchDecision, context: SearchContext) {
        bounds += session?.intDomain(variable)?.max
    }
}
