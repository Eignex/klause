package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class QfLiraSolverPropagationTest {
    @Test
    fun `boolean guarded real implications should conflict during partial checks and complete without branching`() {
        val model = Problem(
            numBoolVars = 2,
            intBounds = openBounds(0),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            factors = arrayOf(
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0)),
                    listOf(BigFraction.ONE),
                    LinearOp.EQ,
                    BigFraction.ZERO,
                    reification = Linear.Reification.IMPLIED,
                    activatorLit = Lit.make(0, true),
                ),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0)),
                    listOf(BigFraction.ONE),
                    LinearOp.EQ,
                    BigFraction.ONE,
                    reification = Linear.Reification.IMPLIED,
                    activatorLit = Lit.make(0, false),
                ),
                realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            ),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useIncrementalSourceRows()
            val session = startedSession(2, component)

            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertNull(session.boolValue(1))

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentCheck.Feasible>(component.check(session))
            val witness = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertEquals(BigFraction.ONE, witness.reals.single())
        }
    }

    @Test
    fun `derived disequality direction should persist across subsequent boolean decisions`() {
        val model = Problem(
            numBoolVars = 3,
            intBounds = openBounds(0),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            factors = arrayOf(
                reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.0),
                reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0),
            ),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.observeCompleteTraversal()
            component.useIncrementalSourceRows()
            val session = startedSession(3, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertIs<ComponentCheck.Feasible>(component.check(session))
            val witness = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(witness.reals.single() > BigFraction.ZERO)

            session.popTo(1)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, false))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, false))))
            assertIs<ComponentCheck.Feasible>(component.check(session))
            val negativeWitness = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(negativeWitness.reals.single() < BigFraction.ZERO)
        }
    }

    @Test
    fun `rows sharing coefficients should keep distinct strict implications after bound strengthening`() {
        val source = freeRealProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            Linear.reified(Lit.make(2, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
                doubleArrayOf(2.0, -3.0), LinearOp.LE, -4.0, strict = true),
            reifiedRealRow(Lit.make(3, true), intArrayOf(0, 1), doubleArrayOf(2.0, -3.0), LinearOp.LE, -4.0),
            reifiedRealRow(Lit.make(4, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 2.0, strict = true),
            numBoolVars = 5,
        )
        val prepared = assertNotNull(prepareExactLiraSource(source, ExecutionControl.Never))
        prepared.open().use { component ->
            component.useIncrementalLinearPropagation()
            val session = sessionWithoutAtoms(component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertNull(session.boolValue(2))
            assertEquals(true, session.boolValue(3))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(4, true))))

            assertEquals(true, session.boolValue(2))
        }
    }

    @Test
    fun `prepared rows with shared coefficients should preserve distinct strict thresholds`() {
        val source = Problem(3, intBounds = openBounds(0), factors = arrayOf(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.GE, 2.0),
            Linear.reified(Lit.make(2, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
                doubleArrayOf(1.0, -1.0), LinearOp.LE, 2.0, strict = true),
        ), numRealVars = 2, realLower = DoubleArray(2) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(2) { Double.POSITIVE_INFINITY })
        val prepared = assertNotNull(prepareExactLiraSource(source, ExecutionControl.Never))
        prepared.open().use { component ->
            val session = sessionWithoutAtoms(component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            session.popTo(0)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))

            assertIs<SearchResult.Satisfied>(session.solve(3))
        }
    }

    @Test
    fun `affine guard implications should use current bound premises after backtracking`() {
        for (strict in listOf(false, true)) {
            val source = freeRealProblem(
                reifiedRealRow(Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(2.0, -3.0), LinearOp.LE, 1.0, strict),
                Linear.reified(Lit.make(1, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
                    doubleArrayOf(-4.0, 6.0), LinearOp.GE, -2.0, strict),
                numBoolVars = 3,
            )
            ExactLiraSearchComponent(source).use { component ->
                component.useIncrementalLinearPropagation()
                val session = sessionWithoutAtoms(component)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
                assertEquals(true, session.boolValue(1))
                assertEquals(setOf(Lit.make(0, false), Lit.make(1, true)),
                    assertNotNull(session.reasonFor(1)).literals.toSet())
                session.popTo(0)

                for (truth in listOf(false, true)) {
                    assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, truth))))

                    assertEquals(truth, session.boolValue(0))
                    assertEquals(setOf(Lit.make(1, !truth), Lit.make(0, truth)),
                        assertNotNull(session.reasonFor(0)).literals.toSet())
                    assertNull(session.boolValue(2))
                    session.popTo(0)
                }
            }
        }
    }

    @Test
    fun `incremental root refresh should substitute a column fixed by a later source row`() {
        for (strict in listOf(false, true)) {
            val source = freeRealProblem(
                Linear.exact(intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
                    listOf(BigFraction.ONE, BigFraction.ofLong(2)), LinearOp.LE, BigFraction.ONE, strict),
                Linear.exact(intArrayOf(Term.ofRealVar(1)), listOf(BigFraction.ONE),
                    LinearOp.EQ, BigFraction.ZERO),
                reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0, strict),
                reifiedRealRow(Lit.make(1, true), intArrayOf(2), doubleArrayOf(1.0), LinearOp.LE, 3.0),
                numBoolVars = 3,
                numRealVars = 3,
            )
            val trigger = object : SearchComponent {
                override fun propagate(context: SearchContext): ComponentResult {
                    if (context.boolValue(1) != null) return ComponentResult.Consistent
                    val literal = Lit.make(1, true)
                    return context.imply(literal, SearchExplanation(intArrayOf(literal)))
                }
            }
            ExactLiraSearchComponent(source).use { component ->
                component.useIncrementalLinearPropagation()
                val session = SearchSession(listOf(component, trigger))

                assertIs<ComponentResult.Consistent>(session.initialize())

                assertEquals(true, session.boolValue(0))
                assertContentEquals(intArrayOf(Lit.make(0, true)), assertNotNull(session.reasonFor(0)).literals)
                assertNull(session.boolValue(2))
            }
        }
    }

    @Test
    fun `incremental prepared rows should consume a strict consequence before Boolean completion`() {
        val source = freeRealProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            Linear.reified(Lit.make(2, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
                doubleArrayOf(2.0, -3.0), LinearOp.LE, -4.0, strict = true),
            reifiedRealRow(Lit.make(3, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 2.0, strict = true),
            numBoolVars = 5,
        )
        val prepared = assertNotNull(prepareExactLiraSource(source, ExecutionControl.Never))
        prepared.open().use { component ->
            component.useIncrementalLinearPropagation()
            val session = sessionWithoutAtoms(component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertNull(session.boolValue(2))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))

            assertEquals(true, session.boolValue(2))
            assertNull(session.boolValue(4))
            assertEquals(setOf(Lit.make(0, false), Lit.make(3, false), Lit.make(2, true)),
                assertNotNull(session.reasonFor(2)).literals.toSet())
        }
    }

    @Test
    fun `a strict bound should enable a guard after a closed endpoint declined`() {
        val model = freeRealProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            Linear.reified(Lit.make(2, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
                doubleArrayOf(2.0, -3.0), LinearOp.LE, -4.0, strict = true),
            reifiedRealRow(Lit.make(3, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 2.0, strict = true),
            numBoolVars = 4,
        )
        ExactLiraSearchComponent(model).use { component ->
            component.usePartialLinearPropagation()
            component.reusePartialLinearDeclines()
            val session = sessionWithoutAtoms(component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertNull(session.boolValue(2))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))

            assertEquals(true, session.boolValue(2))
        }
    }

    @Test
    fun `automatic partial propagation should complete the sole component after its own implication`() {
        val model = freeRealProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0, 1), doubleArrayOf(2.0, -3.0), LinearOp.LE, -4.0),
            numBoolVars = 3,
        )
        for (cached in listOf(false, true)) {
            ExactLiraSearchComponent(model).use { component ->
                component.usePartialLinearPropagation()
                if (cached) component.reusePartialLinearDeclines()
                val session = sessionWithoutAtoms(component)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

                assertEquals(true, session.boolValue(2))
                assertIs<ComponentCheck.Feasible>(component.check(session))
            }
        }
    }

    @Test
    fun `automatic partial propagation should not retain a consequence in the opposite branch`() {
        val model = Problem(2, intBounds = openBounds(), factors = arrayOf(
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 1),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
        ))
        for (cached in listOf(false, true)) {
            ExactLiraSearchComponent(model).use { component ->
                component.usePartialLinearPropagation()
                if (cached) component.reusePartialLinearDeclines()
                val session = sessionWithoutAtoms(component)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
                assertEquals(true, session.boolValue(1))
                session.popTo(0)

                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))

                assertNull(session.boolValue(1))
            }
        }
    }

    @Test
    fun `partial interval propagation should publish a guard with both active bound premises`() {
        val model = freeRealProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0, 1), doubleArrayOf(2.0, -3.0), LinearOp.LE, -4.0),
            numBoolVars = 3,
        )
        ExactLiraSearchComponent(model).use { component ->
            component.usePartialLinearPropagation()
            val session = sessionWithoutAtoms(component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            assertEquals(true, session.boolValue(2))
            assertEquals(setOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true)),
                assertNotNull(session.reasonFor(2)).literals.toSet())
        }
    }

    @Test
    fun `a Boolean term in an arithmetic row should trigger partial propagation`() {
        val factor = Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 0).withRows(
            TaggedLinearRow(
                intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofIntVar(0)),
                IntegerConstants(UnitConsts(2), 0L),
                LinearOp.LE,
            ),
        )
        val model = Problem(
            numBoolVars = 2,
            intBounds = openBounds(),
            factors = arrayOf(factor, Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0)),
        )
        for (incremental in listOf(false, true)) {
            ExactLiraSearchComponent(model).use { component ->
                if (incremental) component.useIncrementalLinearPropagation()
                val session = SearchSession(listOf(component))
                session.initialize()

                assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            }
        }
    }

    // Real columns that are unbounded on both sides.
    private fun freeRealProblem(vararg factors: Factor, numBoolVars: Int, numRealVars: Int = 2) = realProblem(
        *factors,
        numBoolVars = numBoolVars,
        realLower = DoubleArray(numRealVars) { Double.NEGATIVE_INFINITY },
        realUpper = DoubleArray(numRealVars) { Double.POSITIVE_INFINITY },
    )

    @Test
    fun `incremental affine deduction should work when another real column is root fixed`() {
        val model = realProblem(
            realRow(intArrayOf(2), doubleArrayOf(1.0), LinearOp.EQ, 3.0),
            reifiedRealRow(
                Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(2.0, -3.0), LinearOp.LE, 1.0, strict = true,
            ),
            reifiedRealRow(
                Lit.make(1, true), intArrayOf(0, 1), doubleArrayOf(-4.0, 6.0), LinearOp.GE, -2.0, strict = true,
            ),
            numBoolVars = 3,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useIncrementalLinearPropagation()
            val session = startedSession(3, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertEquals(true, session.boolValue(1))
        }
    }

    @Test
    fun `partial linear implication should still fire after retracting an assigned activator`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 2.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.5),
            numBoolVars = 4,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.observeCompleteTraversal()
            component.useIncrementalLinearPropagation()
            val session = startedSession(4, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, false))))
            session.popTo(1)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))

            assertEquals(true, session.boolValue(1))
            assertEquals(
                setOf(Lit.make(0, false), Lit.make(1, true)),
                assertNotNull(session.reasonFor(1)).literals.toSet(),
            )
        }
    }

    @Test
    fun `partial linear implication should fire after retracting an activator above a base bound`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 2.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 5.0),
            reifiedRealRow(Lit.make(3, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.5),
            numBoolVars = 5,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.observeCompleteTraversal()
            component.useIncrementalLinearPropagation()
            val session = startedSession(5, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            session.popTo(1)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            session.popTo(1)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))

            assertEquals(true, session.boolValue(1))
            assertEquals(
                setOf(Lit.make(0, false), Lit.make(1, true)),
                assertNotNull(session.reasonFor(1)).literals.toSet(),
            )
        }
    }

    @Test
    fun `partial linear propagation should still deduce from column bounds when affine slack is unbounded`() {
        val model = freeRealProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, -1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(1), doubleArrayOf(1.0), LinearOp.LE, -2.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.LE, -2.0),
            numBoolVars = 4,
        )
        ExactLiraSearchComponent(model).use { component ->
            component.observeCompleteTraversal()
            component.useIncrementalLinearPropagation()
            val session = startedSession(4, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertNull(session.boolValue(2))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertEquals(true, session.boolValue(2))
        }
    }
}
