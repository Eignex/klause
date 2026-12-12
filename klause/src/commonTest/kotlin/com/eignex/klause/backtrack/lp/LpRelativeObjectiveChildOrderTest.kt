package com.eignex.klause.backtrack.lp

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpRelativeObjectiveChildOrderTest {
    @Test
    fun `one possible competitor leaves relative child order disabled`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L))

        assertFalse(LpRelativeObjectiveChildOrder.supports(objective))
    }

    @Test
    fun `two possible competitors admit relative child order`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, -3L, 3L))

        assertTrue(LpRelativeObjectiveChildOrder.supports(objective))
    }

    @Test
    fun `live comparable rival avoids charging for the rest of the scan`() {
        val coefficients = longArrayOf(3L, 10L, 1L)
        val objective = LinearObjective(intCoefficients = coefficients)
        val session = PropagationSession(Problem(numBoolVars = 0, numIntVars = coefficients.size,
            intDomains = Array(coefficients.size) { IntDomain(0, 1) }, factors = emptyArray()))
        val builder = LpBuilder()
        for (cost in coefficients) builder.addVar(0, 1, cost = cost)
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val columns = IntArray(coefficients.size) { it }
        val relaxation = LpRelaxation(assertNotNull(trail.state.ownerWorkingModel()), columns,
            BooleanArray(columns.size), 0L, columns, IntArray(0))
        val alternatives = listOf(SearchDecision.IntAtMost(0, 0), SearchDecision.IntAtLeast(0, 1))
        var work = 0L
        val order = LpRelativeObjectiveChildOrder(true, {}, { work += it }, { true })
        order.record(relaxation)
        order.optimum(relaxation, 1.0)
        order.order(VarRef.IntVar(0), 2.0, alternatives, session, objective, { 0.75 }, ExecutionControl.Never) {
            trail.state
        }
        val spent = work

        order.record(relaxation)
        order.optimum(relaxation, 1.0)
        order.order(VarRef.IntVar(0), 2.0, alternatives, session, objective, { 0.75 }, ExecutionControl.Never) {
            trail.state
        }

        assertEquals(2L, work - spent)
    }
}
