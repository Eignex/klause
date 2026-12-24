package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioEvent

/**
 * Opt-in single-lane scheduling by charged work. [workLimit] bounds the complete schedule;
 * atomic preparation and verification can overspend. [Portfolio.thompson] uses [seed] for scheduler
 * choices independently of worker seeds. [onEvent] streams events without retaining a trace in the solver.
 * An external cancellation is an emergency stop, with no deadline exposed to worker policy.
 */
class PortfolioDiagnostics(
    /** Containing work limit, including reserved charges for zero-work returns. */
    val workLimit: Long,
    /** Scheduler random seed. */
    val seed: Long = 0L,
    /** Inline sink; exceptions terminate the invocation. */
    val onEvent: (PortfolioEvent) -> Unit = {},
) {
    init {
        require(workLimit > 0L) { "diagnostic work limit must be positive" }
    }
}
