package com.eignex.klause.solver.source

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.preparedWithComponents

/** Source-independent finite model data consumed by the solver pipeline. */
class FiniteSolveShape(
    /** Canonical logical model accepted by deferred finite preparation. */
    val problem: Problem,
    /** Whether the request optimizes an objective. */
    val optimize: Boolean,
    /** Whether the source objective is a maximization. */
    val maximize: Boolean,
    /** Canonical objective minimized by complete engines. */
    val linearObjective: LinearObjective?,
    /** Neutral variable order, value selection and grouping for the finite route. */
    val searchHints: SearchHints? = null,
    /** Component ownership selected from the canonical source model. */
    val componentPlan: ComponentPlan = problem.componentPlan(preferFinite = true),
    /** Original source identity and completion requirements selected by routing. */
    val preparedPlan: PreparedSourcePlan = problem.preparedWithComponents(
        componentPlan,
        objective = linearObjective,
        maximize = maximize,
    ),
    /**
     * Score the caller minimizes over samples of [problem], in place of [linearObjective]. It needs [preparedPlan]
     * from source setup.
     */
    val callerObjective: Objective? = null,
) {
    private var invocation: PreparedSourceInvocation? = null

    init {
        require(callerObjective == null || (optimize && !maximize && linearObjective == null)) {
            "a caller's score is minimized on its own"
        }
    }

    /** Canonical setup binding when this shape was selected from source metadata. */
    val sourceInvocation: PreparedSourceInvocation? get() = invocation

    internal fun bindSourceInvocation(value: PreparedSourceInvocation) {
        require(invocation == null) { "finite shape already belongs to a source invocation" }
        require(value.preparedPlan === preparedPlan) { "finite shape belongs to a different execution plan" }
        invocation = value
    }

    /** Canonical bounded problem consumed by finite orchestration. */
    val finiteProblem: Problem get() = problem
}
