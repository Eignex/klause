package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.ExactOrderedTerms
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IncrementalLiraCoreTest {
    @Test
    fun `incremental column and row addition should preserve slack rows and exact witness soundness`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val y = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            val sumBound = assertNotNull(
                core.normalizeRelation(
                    listOf(realTerm(x, 1), realTerm(y, 1)),
                    LinearOp.LE,
                    BigFraction.ofLong(4),
                    strict = false,
                ),
            )
            core.addUnconditionalRow(sumBound)
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val z = core.addIntVariable(lower = bigIntOf(2), upper = bigIntOf(2))
            val coupled = assertNotNull(
                core.normalizeRelation(
                    listOf(realTerm(x, 1), realTerm(y, 1), SourceBoundTerm(SearchIntValue(z), BigFraction.MINUS_ONE)),
                    LinearOp.GE,
                    BigFraction.ONE,
                    strict = false,
                ),
            )
            core.addUnconditionalRow(coupled)
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, requirePositiveMargin = false),
            )
            assertTrue(core.verifyPointAgainstAllActive(solved.primal))
            val xv = solved.primal[core.realColumn(x)]
            val yv = solved.primal[core.realColumn(y)]
            val zv = solved.primal[core.intColumn(z)]
            assertEquals(BigFraction.ofLong(2), zv)
            assertTrue(xv + yv >= BigFraction.ofLong(3) && xv + yv <= BigFraction.ofLong(4))
        }
    }

    @Test
    fun `strict and weak boundary contradiction should produce minimal Farkas explanation`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable(lower = BigFraction.ZERO)
            val y = core.addRealVariable(lower = BigFraction.ZERO)
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(3))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(y, 1)), LinearOp.LE, BigFraction.ofLong(5), false),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(2, true))),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(x, 1), realTerm(y, 1)), LinearOp.LE, BigFraction.ONE, false),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(x, 1), realTerm(y, 1)), LinearOp.GE, BigFraction.ONE, true),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(1, true))),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val conflict = core.solvePendingConflict(session)
                ?: when (val relaxed = core.solveRelaxation(session, requirePositiveMargin = true)) {
                    is RelaxationSolveOutcome.Conflict -> ComponentResult.Conflict(relaxed.explanation)
                    else -> null
                }
            val explanation = assertNotNull(assertIs<ComponentResult.Conflict>(conflict).explanation)
            assertEquals(setOf(Lit.make(0, false), Lit.make(1, false)), explanation.literals.toSet())
        }
    }

    @Test
    fun `strict interior bounds should produce a strictly interior rational witness`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable(lower = BigFraction.ZERO)
            val y = core.addRealVariable(lower = BigFraction.ZERO)
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(1))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(x, 1), realTerm(y, 1)), LinearOp.GE, BigFraction.ZERO, true),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(x, 1), realTerm(y, 1)), LinearOp.LE, BigFraction.ONE, true),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, requirePositiveMargin = true),
            )
            assertTrue(solved.marginSatisfied)
            val sum = solved.primal[core.realColumn(x)] + solved.primal[core.realColumn(y)]
            assertTrue(sum > BigFraction.ZERO && sum < BigFraction.ONE)
        }
    }

    @Test
    fun `active disequality should derive a forced side from live LP bounds`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable()
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(1))
            val boundRel = assertNotNull(
                core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE, false),
            )
            core.enqueueAssertion(boundRel, SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))), 1)
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val derived = assertNotNull(
                core.disequalitySide(
                    ExactComparison(
                        ExactOrderedTerms(intArrayOf(core.realColumn(x)), listOf(BigFraction.ONE)),
                        BigFraction.ZERO,
                        LinearOp.NE,
                        strict = false,
                        hasReals = true,
                    ),
                ),
            )
            assertEquals(LinearOp.GE, derived.direction)
            val derivedClause = assertNotNull(session.explainAtoms(derived.premise))
            assertEquals(setOf(Lit.make(0, false)), derivedClause.literals.toSet())
        }
    }

    @Test
    fun `violated multi-variable disequality should split and reach an exact witness`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            val y = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            val xTerm = SourceBoundTerm(SearchIntValue(x), BigFraction.ONE)
            val yTerm = SourceBoundTerm(SearchIntValue(y), BigFraction.ONE)
            assertTrue(lira.addRow(listOf(xTerm, yTerm), LinearOp.NE, BigFraction.ofLong(2)))
            assertTrue(lira.addRow(listOf(xTerm), LinearOp.GE, BigFraction.ONE))
            assertTrue(lira.addRow(listOf(yTerm), LinearOp.GE, BigFraction.ONE))

            val session = startedSession(0, lira)
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val xv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            assertNotEquals(bigIntOf(2), xv + yv)
            assertTrue(xv >= BIG_ONE && yv >= BIG_ONE)
        }
    }

    @Test
    fun `Farkas conflict explanation should exclude unrelated active guards`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addRealVariable()
            val y = lira.addRealVariable()
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(realTerm(x, 1)),
                    LinearOp.LE,
                    BigFraction.ONE,
                    reified = false,
                ),
            )
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(1, true),
                    listOf(realTerm(x, 1)),
                    LinearOp.GE,
                    BigFraction.ofLong(3),
                    reified = false,
                ),
            )
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(2, true),
                    listOf(realTerm(y, 1)),
                    LinearOp.GE,
                    BigFraction.ZERO,
                    reified = false,
                ),
            )

            val session = startedSession(3, lira)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            val explanation = assertNotNull(conflict.explanation)
            assertEquals(setOf(Lit.make(0, false), Lit.make(1, false)), explanation.literals.toSet())
        }
    }

    @Test
    fun `trail retraction should clear scoped strict bounds disequalities and restore sibling feasibility`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable()
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(2))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            core.addUnconditionalRow(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ZERO, false)),
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(1))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.LE, BigFraction.ZERO, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.NE, BigFraction.MINUS_ONE, false),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            assertEquals(1, core.activeStrictCount)
            assertEquals(1, core.activeDisequalities.size)

            session.popTo(0)
            core.retract(0)
            assertEquals(0, core.activeStrictCount)
            assertTrue(core.activeDisequalities.isEmpty())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertTrue(core.atLevel(1))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.LE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(1, true))),
                1,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, requirePositiveMargin = false),
            )
            val xv = solved.primal[core.realColumn(x)]
            assertTrue(xv >= BigFraction.ZERO && xv <= BigFraction.ONE)
            assertTrue(core.verifyPointAgainstAllActive(solved.primal))
        }
    }

    @Test
    fun `incremental core lattice reduction should explain unbounded integer parity contradictions`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addIntVariable()
            val y = core.addIntVariable()
            val z = core.addIntVariable()
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(2))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertTrue(core.atLevel(2))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(
                            SourceBoundTerm(SearchIntValue(x), BigFraction.ONE),
                            SourceBoundTerm(SearchIntValue(y), BigFraction.ofLong(-2)),
                        ),
                        LinearOp.EQ,
                        BigFraction.ZERO,
                        strict = false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(
                            SourceBoundTerm(SearchIntValue(x), BigFraction.ONE),
                            SourceBoundTerm(SearchIntValue(z), BigFraction.ofLong(2)),
                        ),
                        LinearOp.EQ,
                        BigFraction.ONE,
                        strict = false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(1, true))),
                2,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val outcome = assertIs<LatticeReductionOutcome.Infeasible>(
                core.tryLatticeReduction(session, ExecutionControl.Never),
            )
            val explanation = assertNotNull(outcome.explanation)
            assertEquals(setOf(Lit.make(0, false), Lit.make(1, false)), explanation.literals.toSet())
        }
    }

    @Test
    fun `exact linear component lattice reduction should explain guarded parity contradictions`() {
        val model = intProblem(
            openBounds(3),
            Linear.reified(Lit.make(0, true), intArrayOf(1, -2), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(intArrayOf(1, 2), intArrayOf(0, 2), LinearOp.EQ, 1),
            numBoolVars = 1,
        )
        ExactLiraSearchComponent(model).use { component ->
            val session = startedSession(1, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertEquals(null, component.nextBranch(session))
            val conflict = assertIs<ComponentCheck.Infeasible>(component.check(session))
            val explanation = assertNotNull(conflict.explanation)
            assertEquals(setOf(Lit.make(0, false)), explanation.literals.toSet())

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            val solved = assertIs<SearchResult.Satisfied>(session.solve(1))
            val ints = assertNotNull(solved.model.valueOf(component.assignmentKey)).ints
            assertEquals(BIG_ONE, ints[0] + bigIntOf(2) * ints[2])
            assertNotEquals(BIG_ZERO, ints[0] - bigIntOf(2) * ints[1])
        }
    }

    @Test
    fun `pure integer GCD divisibility contradiction should explain its guard`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable()
            val y = lira.addIntVariable()
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(
                        SourceBoundTerm(SearchIntValue(x), BigFraction.ofLong(2)),
                        SourceBoundTerm(SearchIntValue(y), BigFraction.ofLong(2)),
                    ),
                    LinearOp.EQ,
                    BigFraction.ONE,
                    reified = false,
                ),
            )

            val session = startedSession(1, lira)
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertEquals(setOf(Lit.make(0, false)), assertNotNull(conflict.explanation).literals.toSet())
        }
    }

    @Test
    fun `pure integer strict inequalities should tighten to an exact integral witness`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable()
            val y = lira.addIntVariable()
            val terms = listOf(
                SourceBoundTerm(SearchIntValue(x), BigFraction.ONE),
                SourceBoundTerm(SearchIntValue(y), BigFraction.ONE),
            )
            assertTrue(lira.addRow(terms, LinearOp.LE, BigFraction.ofLong(2), strict = true))
            assertTrue(lira.addRow(terms, LinearOp.GE, BigFraction.ZERO, strict = true))

            val session = startedSession(0, lira)
            val solved = assertIs<SearchResult.Satisfied>(session.solve(0))
            val xv = assertNotNull(solved.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(solved.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            assertEquals(BIG_ONE, xv + yv)
            assertFalse(lira.core.declined)
        }
    }
}
