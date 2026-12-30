package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class GccFlowBuilderTest {

    @Test
    fun `packed count repair should move a surplus assignment through the drain`() {
        val variables = 18
        val values = 3
        val firstValue = 2 + variables
        val superSource = firstValue + values
        val drain = superSource + 1
        val state = PropagationState(Problem(0, 0, emptyArray(), emptyArray()), Assumptions.None)
        val flow = GccFlowBuilder(state.finiteWork)
        val replay = GccAssignmentReplay(variables, values)
        val choices = IntArray(variables * values) { -1 }
        flow.reset(drain + 1)
        repeat(variables) { flow.addEdge(0, 2 + it, 0) }
        for (i in 0 until variables) {
            choices[i * values] = flow.addEdge(2 + i, firstValue, 1)
            if (i == 0) choices[1] = flow.addEdge(2 + i, firstValue + 1, 1)
        }
        repeat(values) { replay.aboveMinimum[it] = flow.addEdge(firstValue + it, 1, if (it < 2) 1 else 0) }
        flow.addEdge(1, 0, 0)
        replay.remainingTotal = flow.addEdge(1, drain, 1)
        repeat(variables) { replay.supply[it] = flow.addEdge(superSource, 2 + it, 1) }
        repeat(values) { replay.minimum[it] = flow.addEdge(firstValue + it, drain, if (it == 0) variables - 1 else 0) }
        check(flow.maxFlow(superSource, drain, variables, repairing = false) == variables)
        check(flow.flowOf(replay.aboveMinimum[0]) == 1)
        flow.freeze(state, choices, replay, variableCounts = true)
        val lower = intArrayOf(variables - 1, 1, 0)
        val upper = intArrayOf(variables - 1, 1, 0)

        replay.growCountCapacities(flow, lower, upper, remaining = 0)
        assertTrue(replay.setCountCapacities(flow, lower, upper, remaining = 0, fullyAssigned = true))

        assertEquals(1, flow.flowOf(replay.minimum[1]))
    }
}
