package com.eignex.klause.portfolio

import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl

// The stage returns an incumbent checked in the same model and objective scope as the ordinary worker.
internal class PortfolioStartup(
    val label: String,
    val workLimit: Long,
    val decisionsSpent: () -> Boolean = { false },
    val improve: (Sample?, ExecutionControl) -> MinimizeResult.WithSample?,
) {
    val sliceWork = (workLimit / 4L).coerceAtLeast(1L)
}
