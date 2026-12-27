package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.solver.execution.SearchComponentOpening
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.IntVariableOwner
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.theory.qflra.ExactLiraAssignment
import com.eignex.klause.theory.qflra.PreparedExactLiraComponentFactory
import com.eignex.klause.theory.qflra.prepareExactLiraSource

internal fun ComponentPlan.theoryComponentFactory(
    fragment: Problem,
    preparedSource: () -> PreparedExactLiraComponentFactory?,
): ((SearchComponentOpening) -> List<SearchComponent>)? {
    fun exact(
        opening: SearchComponentOpening,
        contribution: (ExactLiraAssignment, SearchModel) -> Unit,
    ): List<SearchComponent> {
        val factory = preparedSource() ?: prepareExactLiraSource(fragment, opening.cancellation)
        if (factory == null) return listOf(object : SearchComponent {
            override fun initialize(context: SearchContext): ComponentResult = ComponentResult.Indeterminate
            override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Indeterminate
        })
        return listOf(factory.open(cpIntVars, contribution).also { component ->
            opening.ownComponent(component)
            component.useSolveStop(opening.theorySolveStop)
            if (theoryPipeline == ProblemPipeline.EXACT_LIRA) component.useIntegerDifferenceStructure()
            if (theoryPipeline == ProblemPipeline.EXACT_LRA) component.useRealDifferenceStructure()
            opening.smtStats?.let(component::observeWith)
        })
    }
    return when (theoryPipeline) {
        ProblemPipeline.EXACT_LRA -> { opening ->
            exact(opening) { assignment, model ->
                assignment.reals.forEachIndexed { variable, value ->

                    model.contribute(SearchExactRealValue(SourceRealId(variable)), value)
                }
            }
        }

        ProblemPipeline.EXACT_LIRA -> { opening ->
            exact(opening) { assignment, model ->
                assignment.ints.forEachIndexed { variable, value ->
                    if (intOwner(variable) == IntVariableOwner.THEORY) {
                        model.contribute(SearchExactIntValue(SourceIntId(variable)), value)
                    }
                }
                assignment.reals.forEachIndexed { variable, value ->

                    model.contribute(SearchExactRealValue(SourceRealId(variable)), value)
                }
            }
        }

        ProblemPipeline.FINITE_CP -> null

        ProblemPipeline.UNSUPPORTED_OPEN -> { _ ->
            error("no complete theory component covers the selected fragment")
        }
    }
}
