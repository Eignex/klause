package com.eignex.klause.solver.execution

import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.portfolio.ArmFault

/** What a caller adds to the finite execution of a source; every other route ignores it. */
class SourceFiniteOptions(
    /** Most samples an enumeration emits, or null for all of them. */
    val solutionCap: Long? = null,
    /** Advisory wall-clock allowance for the LP components of the fixed engine. */
    val solveBudgetMillis: Long? = null,
    /** Whether the caller's own deadline has passed, or null to follow the request's timeout. */
    val deadlineExceeded: (() -> Boolean)? = null,
    /** Event sink of the fixed engine. */
    val onEvent: ((SearchEvent) -> Unit)? = null,
    /** Event sink of a portfolio, told which worker emitted. */
    val onPortfolioEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
    /** Told about each portfolio arm quarantined for a result the model refutes. */
    val onPortfolioFault: ((ArmFault) -> Unit)? = null,
)
