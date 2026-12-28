package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class IntegerDifferencePropagationTest {
    private fun guardedDifference(guard: Int, a: Int, b: Int, bound: Int) =
        Linear.reified(Lit.make(guard, true), intArrayOf(1, -1), intArrayOf(a, b), LinearOp.LE, bound)

    @Test
    fun `a refuted guard should imply the adjacent integer bound`() {
        // Not `x0 - x1 <= 0` leaves no integer short of `x1 - x0 <= -1`.
        val model = intProblem(
            openBounds(2), guardedDifference(0, 0, 1, 0), guardedDifference(1, 1, 0, -1), numBoolVars = 3,
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useIntegerDifferenceStructure()
            val session = startedSession(3, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))

            assertEquals(true, session.boolValue(1))
            assertEquals(
                setOf(Lit.make(0, true), Lit.make(1, true)),
                session.reasonFor(1)?.literals?.toSet(),
            )
        }
    }

    @Test
    fun `guard implications should follow the edges left after a retraction`() {
        val model = intProblem(
            openBounds(3),
            guardedDifference(0, 0, 1, -1), guardedDifference(1, 1, 2, -1), guardedDifference(2, 2, 0, -1),
            numBoolVars = 4,
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useIntegerDifferenceStructure()
            val session = startedSession(4, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertEquals(false, session.boolValue(2))
            session.popTo(1)
            assertNull(session.boolValue(2))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))

            assertEquals(false, session.boolValue(1))
        }
    }

    @Test
    fun `a relative branch should conflict with a guard chosen before it was added`() {
        val model = intProblem(
            openBounds(2),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 3),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0),
            guardedDifference(0, 0, 1, 1),
            numBoolVars = 2,
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useIntegerDifferenceStructure()
            val session = startedSession(2, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            val branch = assertNotNull(component.nextBranch(session)).first()

            val conflict = assertIs<ComponentResult.Conflict>(session.push(branch))

            assertEquals(
                setOf(Lit.make(0, false), assertNotNull(session.atomLiteral(branch)).xor(1)),
                conflict.explanation?.literals?.toSet(),
            )
        }
    }
}
