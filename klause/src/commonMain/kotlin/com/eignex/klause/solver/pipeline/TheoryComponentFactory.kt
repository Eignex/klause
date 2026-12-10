package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.solver.result.SmtStatsSink
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.theory.qflra.ExactLiraAssignment
import com.eignex.klause.theory.qflra.PreparedExactLiraComponentFactory
import com.eignex.klause.theory.qflra.prepareExactLiraSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PrimaryWorkerStage
import com.eignex.klause.util.measurePrimaryWorkerCost

internal fun ComponentPlan.theoryComponent(
    spec: Problem,
    smtStats: SmtStatsSink? = null,
    theorySolveStop: ExecutionControl? = null,
): SearchComponent? =
    openTheoryComponent(encodedTheoryFragment(spec) ?: theoryFragment(spec), smtStats, theorySolveStop)

@Suppress("TooGenericExceptionCaught") // Invocation cleanup preserves an arbitrary primary failure.
internal fun ComponentPlan.openTheoryComponent(
    fragment: Problem,
    smtStats: SmtStatsSink? = null,
    theorySolveStop: ExecutionControl? = null,
    preparedSource: PreparedExactLiraComponentFactory? = null,
): SearchComponent? {
    val resources = SearchInvocationResources()
    val opening = SearchComponentOpening(ExecutionControl.Never, smtStats, theorySolveStop, resources)
    return try {
        theoryComponentFactory(fragment) { preparedSource }?.invoke(opening)?.single()
    } catch (failure: Throwable) {
        resources.closeAfter(failure)
        throw failure
    }
}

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
        val component = measurePrimaryWorkerCost(PrimaryWorkerStage.EXACT_COMPONENT_OPEN) {
            factory.open(cpIntVars, contribution)
        }
        return listOf(component.also {
            opening.ownComponent(component)
            component.useSolveStop(opening.theorySolveStop)
            if (theoryPipeline == ProblemPipeline.EXACT_LIRA) component.useIntegerDifferenceStructure()
            opening.smtStats?.let(component::observeWith)
            if (opening.openHintFlips != null) {
                component.partialPointHints(opening.cancellation)?.let { (variables, hints) ->
                    opening.registerCandidateHints(
                        variables, hints, component::releasePartialPointHints,
                        component::partialPointHintAvailable, component::partialPointHintBool,
                        openHintFlips = opening.openHintFlips,
                    )
                }
            }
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
