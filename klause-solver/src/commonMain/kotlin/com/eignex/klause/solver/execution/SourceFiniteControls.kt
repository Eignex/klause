package com.eignex.klause.solver.execution

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
sealed interface SourceFiniteControls {
    val engine: FiniteEngine
    val cancellation: ExecutionControl
    val nodeBudget: NodeBudget?
    val randomSeed: Long?

    @InternalKlauseApi
    class Backtrack(val params: BacktrackParams) : SourceFiniteControls {
        override val engine = FiniteEngine.BACKTRACK
        override val cancellation get() = params.cancellation
        override val nodeBudget get() = params.nodeBudget
        override val randomSeed get() = params.randomSeed
    }

    @InternalKlauseApi
    class LocalSearch(val params: LocalSearchParams) : SourceFiniteControls {
        override val engine = FiniteEngine.LOCAL_SEARCH
        override val cancellation get() = params.cancellation
        override val nodeBudget get() = params.nodeBudget
        override val randomSeed get() = params.randomSeed
    }
}
