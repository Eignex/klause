package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.propagation.withPropagation
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertEquals
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

// Branches in input order from the lowest value.
internal fun inputOrderParams(variableSelector: VariableSelector = InputOrder) = BacktrackParams(
    randomSeed = 0L,
    variableSelector = variableSelector, valueSelector = IndomainMin, pbLearning = false,
)

// Another slice repeats the terminal `stopped` and charges nothing.
internal fun CoreGuidedSearch.assertStaysStopped(
    stopped: MinimizeResult?,
    caller: ExecutionControl = ExecutionControl.Never,
) {
    val charged = work
    val resumed = runSlice(caller, Long.MAX_VALUE, -1L) { error("published after stopping") }
    assertEquals(stopped, resumed)
    assertEquals(charged, work)
}

internal fun repeatedQueryProblem(conditional: Boolean = false) =
    Problem(8, 0, emptyArray(), buildList<Factor> {
        val guard = if (conditional) intArrayOf(Lit.make(0, true), Lit.make(3, true))
        else intArrayOf(Lit.make(0, true))
        for (signs in 0..3) {
            add(Clause(guard + intArrayOf(Lit.make(1, signs and 1 == 0), Lit.make(2, signs and 2 == 0))))
            add(Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true),
                Lit.make(5, signs and 1 == 0), Lit.make(6, signs and 2 == 0))))
        }
        if (conditional) add(Clause(intArrayOf(Lit.make(3, false), Lit.make(0, false))))
    }).bake()

internal class ClockJumpOnDecision(private val clock: TestTimeSource) : SearchComponent {
    var interrupted = false

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (!interrupted && context.decisionLevel > 0 && decision is SearchDecision.Bool &&
            Lit.variable(decision.literal) != 0
        ) {
            interrupted = true
            clock += 2.seconds
        }
        return ComponentResult.Consistent
    }
}

internal fun observingHard(hard: Factor, observe: (PropagationState) -> Unit) =
    FactorProjectionProviders.Empty.withPropagation(
        PropagationProjectionProvider { factor ->
            if (factor != hard) {
                BuiltInPropagationProjectionProvider.select(factor)
            } else {
                PropagationProjection(PropagationCapability.SOUND_FILTERING, AssignmentCheckCapability.EXACT) { view ->
                    val delegate = view.propagatorProjection()
                    object : Propagator by delegate {
                        override fun propagate(state: PropagationState, factorId: Int): Boolean {
                            observe(state)
                            return delegate.propagate(state, factorId)
                        }
                    }
                }
            }
        },
    )
