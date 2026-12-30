package com.eignex.klause.solver.execution

import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.WeightedIndependentLayout
import com.eignex.klause.stats.PresolveStats
import kotlin.time.Duration

/** The finite model handed from policy to a concrete search engine. */
class FinitePipelinePreparation(
    /** Prepared model, or the canonical model when presolve returned a terminal infeasibility. */
    val problem: Problem,
    /** Objective re-fitted to [problem], or null for satisfiability. */
    val objective: LinearObjective?,
    /** Lifts a prepared-model assignment to the source model. */
    val reconstruct: (Sample) -> Sample,
    /** Preparation statistics, retained even when every analysis is empty. */
    val presolve: PresolveStats?,
    /** Time spent baking the source problem before this preparation began. */
    val constructionBakeElapsed: Duration = Duration.ZERO,
) {
    internal var sourceMapping: SourceMapping? = null
    internal var executionPlan: PreparedSourcePlan? = null
    internal var layout: IndependentLayout? = null
    internal var weightedLayout: WeightedIndependentLayout? = null

    internal fun executableProblem(): BakedProblem = requireNotNull(problem as? BakedProblem) {
        "a nonterminal finite preparation must produce a BakedProblem"
    }
}
