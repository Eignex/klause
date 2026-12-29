package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class QfLiraSolverSourceScopeTest {
    @Test
    fun `a dormant guard should leave the partial relaxation smaller than the active one`() {
        val source = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 0.0),
            reifiedRealRow(Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.EQ, 2.0),
            numBoolVars = 2,
            realLower = DoubleArray(2) { -5.0 },
            realUpper = DoubleArray(2) { 5.0 },
        )
        var rows: Int? = null
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(LpSolveContext(onQuery = { rows = it.model.m }))
            component.useIncrementalSourceRows()
            val session = startedSession(2, component)
            val dormant = assertNotNull(rows)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertTrue(assertNotNull(rows) > dormant)
        }
    }

    @Test
    fun `a delayed batch should retain rows supported above the popped decision`() {
        val source = realProblem(
            reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 4.0),
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            numBoolVars = 2,
        )
        val stats = SmtStatsSink()
        ExactLiraSearchComponent(source).use { component ->
            component.observeWith(stats)
            component.observeCompleteTraversal()
            component.useIncrementalSourceRows()
            val session = startedSession(2)
            assertIs<ComponentResult.Consistent>(component.initialize(session))
            for (variable in 0..1) {
                val decision = SearchDecision.Bool(Lit.make(variable, true))
                assertIs<ComponentResult.Consistent>(session.push(decision))
                assertIs<ComponentResult.Consistent>(component.assert(decision, session))
            }
            assertIs<ComponentResult.Consistent>(component.propagate(session))

            session.popTo(1)
            component.retract(1)

            val stages = assertNotNull(stats.snapshot().completeSearchStages)
            assertTrue(stages.getValue("INCREMENTAL_SOURCE_INVALIDATION") == 0L)
        }
    }

    @Test
    fun `a sibling guard should rebind the continuation and replace the old witness`() {
        val source = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 0.0),
            Linear.exact(
                intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
                listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                LinearOp.GE, BigFraction.ofLong(2),
                reification = Linear.Reification.IMPLIED,
                activatorLit = Lit.make(0, true),
            ),
            Linear.exact(
                intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
                listOf(BigFraction.ONE, BigFraction.ofLong(2)),
                LinearOp.GE, BigFraction.ofLong(2),
                reification = Linear.Reification.IMPLIED,
                activatorLit = Lit.make(0, false),
            ),
            numBoolVars = 1,
            realLower = DoubleArray(2) { -5.0 },
            realUpper = DoubleArray(2) { 5.0 },
        )
        val stats = SmtStatsSink()
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction().copy(exactContinuationLimits = null))
            component.observeWith(stats)
            component.useIncrementalSourceRows()
            val session = startedSession(1, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentCheck.Feasible>(session.check())
            val first = assertNotNull(session.model().valueOf(component.assignmentKey)).reals
            assertTrue(first[0] - first[1] >= BigFraction.ofLong(2))
            val before = stats.snapshot().continuation

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))

            assertIs<ComponentCheck.Feasible>(session.check())
            val second = assertNotNull(session.model().valueOf(component.assignmentKey)).reals
            assertEquals(BigFraction.ZERO, second[0] + second[1])
            assertTrue(second[0] + BigFraction.ofLong(2) * second[1] >= BigFraction.ofLong(2))
            val after = stats.snapshot().continuation
            assertTrue(after.resumes > before.resumes)
            assertEquals(before.invalidations, after.invalidations)
        }
    }

    @Test
    fun `a new branch expression should invalidate the old continuation`() {
        val source = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 0.0),
            realLower = DoubleArray(2) { -5.0 },
            realUpper = DoubleArray(2) { 5.0 },
        )
        val stats = SmtStatsSink()
        ExactLiraSearchComponent(source).use { component ->
            component.solveWith(declinedReconstruction().copy(exactContinuationLimits = null))
            component.observeWith(stats)
            component.useIncrementalSourceRows()
            val session = startedSession(0, component)
            val first = session.realSplit(BigFraction.ONE.negated())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(first.positive)))
            val before = stats.snapshot().continuation
            val difference = listOf(
                SourceBoundTerm(SearchRealValue(1), BigFraction.ONE),
                SourceBoundTerm(SearchRealValue(0), BigFraction.MINUS_ONE),
            )
            val next = assertNotNull(SourceBoundAtom.rationalSplit(session, difference, BigFraction.MINUS_ONE))

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(next.positive)))

            assertIs<ComponentCheck.Feasible>(session.check())
            val point = assertNotNull(session.model().valueOf(component.assignmentKey)).reals
            assertTrue(point[1] - point[0] <= BigFraction.MINUS_ONE)
            assertTrue(stats.snapshot().continuation.invalidations > before.invalidations)
        }
    }
}
