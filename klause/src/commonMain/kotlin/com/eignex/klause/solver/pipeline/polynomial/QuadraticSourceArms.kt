package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourceSolveArm

// The searches the source brings to a quadratic portfolio, each limited to [decisionLimit] decisions. [completion]
// opens what extends the points of one worker within its share of the native work.
internal class QuadraticSourceArms(
    val arms: List<SourceSolveArm>,
    val decisionLimit: Long,
    val completion: (PortfolioWorkerSlot, QuadraticNativeScope) -> SourcePointCompletion,
)
