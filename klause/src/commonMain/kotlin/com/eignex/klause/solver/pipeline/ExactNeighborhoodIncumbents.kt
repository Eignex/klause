package com.eignex.klause.solver.pipeline

import com.eignex.klause.portfolio.PortfolioLifecycleKind
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class ExactNeighborhoodIncumbents(
    val current: () -> VerifiedIncumbent<Sample, BigFraction>?,
    val coordinate: (Sample, Int) -> BigFraction,
    val check: (ExactNeighborhoodCondition, ExecutionControl, () -> Unit) -> ExactNeighborhoodResult,
    val observe: (PortfolioLifecycleKind, Long) -> Unit,
)
