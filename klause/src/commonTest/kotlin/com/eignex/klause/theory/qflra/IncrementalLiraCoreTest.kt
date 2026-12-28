package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.ExactOrderedTerms
import com.eignex.klause.lp.bounding.LpEffortProfile
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.Cancellation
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
import kotlin.test.assertNull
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
    fun `trail retraction should undo scoped strict bounds and disequalities on sibling branch`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addRealVariable(lower = BigFraction.ZERO)
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(realTerm(x, 1)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                    strict = true,
                    reified = false,
                ),
            )
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(realTerm(x, 1)),
                    LinearOp.NE,
                    BigFraction.ZERO,
                    reified = false,
                ),
            )
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(1, true),
                    listOf(realTerm(x, 1)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                    reified = false,
                ),
            )

            val session = startedSession(2, lira)
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            val solved = assertIs<SearchResult.Satisfied>(session.solve(2))
            assertEquals(
                BigFraction.ZERO,
                assertNotNull(solved.model.valueOf(SearchExactRealValue(SourceRealId(x)))),
            )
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
        }
    }

    @Test
    fun `incremental component tableau GMI cut should refute guarded fractional leaf and solve sibling`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable()
            val y = lira.addIntVariable()
            val z = lira.addIntVariable()
            val firstTerms = listOf(
                SourceBoundTerm(SearchIntValue(x), BigFraction.ofLong(4)),
                SourceBoundTerm(SearchIntValue(y), BigFraction.ONE),
                SourceBoundTerm(SearchIntValue(z), BigFraction.ofLong(-5)),
            )
            val secondTerms = listOf(
                SourceBoundTerm(SearchIntValue(x), BigFraction.ofLong(4)),
                SourceBoundTerm(SearchIntValue(y), BigFraction.MINUS_ONE),
                SourceBoundTerm(SearchIntValue(z), BigFraction.ofLong(-3)),
            )
            assertTrue(lira.addGuardedRow(Lit.make(0, true), firstTerms, LinearOp.GE, BigFraction.ONE))
            assertTrue(lira.addRow(firstTerms, LinearOp.LE, BigFraction.ofLong(2)))
            assertTrue(lira.addRow(secondTerms, LinearOp.GE, BigFraction.ONE))
            assertTrue(lira.addRow(secondTerms, LinearOp.LE, BigFraction.ofLong(2)))

            val session = startedSession(1, lira)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertNull(lira.nextBranch(session))
            val conflict = assertIs<ComponentCheck.Infeasible>(lira.check(session))
            assertEquals(setOf(Lit.make(0, false)), assertNotNull(conflict.explanation).literals.toSet())

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            val solved = assertIs<SearchResult.Satisfied>(session.solve(1))
            val xv = assertNotNull(solved.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(solved.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            val zv = assertNotNull(solved.model.valueOf(SearchExactIntValue(SourceIntId(z))))
            val first = bigIntOf(4) * xv + yv - bigIntOf(5) * zv
            val second = bigIntOf(4) * xv - yv - bigIntOf(3) * zv
            assertTrue(first <= BIG_ZERO)
            assertTrue(second >= BIG_ONE && second <= bigIntOf(2))
        }
    }

    @Test
    fun `incremental component should recover an exact witness when exact LP reconstruction declines`() {
        IncrementalLiraComponent().use { lira ->
            lira.solveWith(declinedReconstruction(column = 1))
            val x = lira.addIntVariable()
            val y = lira.addIntVariable()
            val xTerm = SourceBoundTerm(SearchIntValue(x), BigFraction.ONE)
            val yTerm = SourceBoundTerm(SearchIntValue(y), BigFraction.ONE)
            assertTrue(lira.addGuardedRow(Lit.make(0, true), listOf(xTerm, yTerm), LinearOp.EQ, BigFraction.ofLong(3)))
            assertTrue(lira.addRow(listOf(xTerm), LinearOp.GE, BigFraction.ONE))
            assertTrue(lira.addRow(listOf(yTerm), LinearOp.GE, BigFraction.ofLong(2)))

            val session = startedSession(1, lira, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))
            val result = assertIs<SearchResult.Satisfied>(session.solve(1))
            assertEquals(BIG_ONE, assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x)))))
            assertEquals(bigIntOf(2), assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(y)))))
        }
    }

    @Test
    fun `incremental component should recover a fractional relaxation point when exact LP reconstruction declines`() {
        IncrementalLiraComponent().use { lira ->
            lira.solveWith(declinedReconstruction(column = 1, error = 1e-8))
            val x = lira.addIntVariable()
            val y = lira.addIntVariable()
            val xTerm = SourceBoundTerm(SearchIntValue(x), BigFraction.ofLong(2))
            val yTerm = SourceBoundTerm(SearchIntValue(y), BigFraction.ONE)
            val negYTerm = SourceBoundTerm(SearchIntValue(y), BigFraction.MINUS_ONE)
            assertTrue(lira.addGuardedRow(Lit.make(0, true), listOf(xTerm, negYTerm), LinearOp.EQ, BigFraction.ZERO))
            assertTrue(lira.addRow(listOf(yTerm), LinearOp.GE, BigFraction.ONE))
            assertTrue(lira.addRow(listOf(yTerm), LinearOp.LE, BigFraction.ofLong(3)))

            val session = startedSession(1, lira, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))
            val result = assertIs<SearchResult.Satisfied>(session.solve(1))
            assertEquals(BIG_ONE, assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x)))))
            assertEquals(bigIntOf(2), assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(y)))))
        }
    }

    @Test
    fun `incremental component should refute a strict mixed residual citing only active guards`() {
        IncrementalLiraComponent().use { lira ->
            lira.solveWith(declinedReconstruction(column = 1))
            val r0 = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(8))
            val r1 = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(8))
            val r2 = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(8))
            val r3 = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(8))
            val x = lira.addIntVariable()
            val xTerm = SourceBoundTerm(SearchIntValue(x), BigFraction.ONE)
            val sumReals = listOf(realTerm(r0, 1), realTerm(r1, 1), realTerm(r2, -1))
            assertTrue(
                lira.addRow(
                    sumReals + SourceBoundTerm(SearchIntValue(x), BigFraction.MINUS_ONE),
                    LinearOp.EQ,
                    BigFraction.ZERO,
                ),
            )
            assertTrue(lira.addGuardedRow(Lit.make(0, true), sumReals, LinearOp.LE, BigFraction.ONE, strict = true))
            assertTrue(lira.addGuardedRow(Lit.make(1, true), listOf(xTerm), LinearOp.GE, BigFraction.ONE))
            assertTrue(lira.addGuardedRow(Lit.make(2, true), listOf(realTerm(r3, 1)), LinearOp.GE, BigFraction.ONE))

            val session = startedSession(3, lira)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertEquals(
                setOf(Lit.make(0, false), Lit.make(1, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }

    @Test
    fun `incremental component mixed completion should split to exclude a refuted integer guess`() {
        IncrementalLiraComponent().use { lira ->
            lira.solveWith(declinedReconstruction(column = 5, error = 1.0))
            val r0 = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(8))
            val r1 = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(8))
            val r2 = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(8))
            val r3 = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(8))
            val x = lira.addIntVariable()
            val xTerm = SourceBoundTerm(SearchIntValue(x), BigFraction.ONE)
            val sumReals = listOf(realTerm(r0, 1), realTerm(r1, 1), realTerm(r2, -1))
            assertTrue(
                lira.addRow(
                    sumReals + SourceBoundTerm(SearchIntValue(x), BigFraction.MINUS_ONE),
                    LinearOp.EQ,
                    BigFraction.ZERO,
                ),
            )
            assertTrue(lira.addGuardedRow(Lit.make(0, true), sumReals, LinearOp.LE, BigFraction.ONE, strict = true))
            assertTrue(lira.addGuardedRow(Lit.make(1, true), listOf(xTerm), LinearOp.LE, BigFraction.ONE))
            assertTrue(lira.addGuardedRow(Lit.make(2, true), listOf(realTerm(r3, 1)), LinearOp.GE, BigFraction.ONE))

            val session = startedSession(3, lira)
            for (variable in listOf(2, 0, 1)) {
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(variable, true))))
            }

            val split = assertNotNull(lira.nextBranch(session)).map {
                val decision = assertIs<RegisteredTheoryDecision>(assertIs<SearchDecision.Theory>(it).decision)
                assertIs<SourceBoundAtom>(decision.payload)
            }
            assertEquals(
                setOf(true to BigFraction.ZERO, false to BigFraction.ONE),
                split.map { it.upper to it.threshold }.toSet(),
            )
        }
    }

    @Test
    fun `repeated missing bound side rejections should back off partial strict margin bound escalations`() {
        var injectRejection = true
        var spentWork = 0L
        var workLimit = Long.MAX_VALUE
        val stop = ExecutionControl(Cancellation { spentWork >= workLimit })
        val context = LpSolveContext(
            engineFactory = TrackingLpFactory { solver, allowance ->
                solver.resolveBounds(allowance)?.let { res ->
                    if (!injectRejection) {
                        res
                    } else {
                        FloatLpResult(
                            basis = Basis(IntArray(0), emptyArray()),
                            objective = 0.0,
                            duals = DoubleArray(res.duals.size) { 1.0 },
                            primal = DoubleArray(res.primal.size),
                            optimal = true,
                            exactState = res.exactState,
                        )
                    }
                }
            },
        )
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            solveContext = context,
            cancellation = stop,
            certificationObserver = object : LpCertificationObserver {
                override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                    if (cost is LpCertifierCost.Metered) spentWork += cost.work
                }

                override fun observeExactInput(accepted: Boolean) = Unit
                override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
                override fun observeBasisVerification(metrics: ExactBasisMetrics) {
                    spentWork += metrics.work
                }

                override fun observeContinuation(metrics: ExactContinuationMetrics) {
                    spentWork += metrics.work
                }
            },
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val w = core.addRealVariable()
            val checks = 24
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(checks + 4))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.GE,
                        BigFraction.ONE,
                        true,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            // Calibrate one rejected bound escalation, then cap the logical allowance well below unbacked-off work.
            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, partialConflictOnly = true, requirePositiveMargin = true, stop = stop),
            )
            val oneRejectionWork = spentWork
            assertTrue(oneRejectionWork > 0L)
            spentWork = 0L
            workLimit = oneRejectionWork * 14L

            for (step in 1..checks) {
                val lit = Lit.make(step, true)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lit)))
                assertTrue(core.atLevel(session.decisionLevel))
                core.enqueueAssertion(
                    assertNotNull(
                        core.normalizeRelation(
                            listOf(realTerm(z, 1)),
                            LinearOp.LE,
                            BigFraction.ofLong((checks + 2 - step).toLong()),
                            false,
                        ),
                    ),
                    SearchAtomPremise.Asserted(SearchDecision.Bool(lit)),
                    session.decisionLevel,
                )
                assertIs<ComponentResult.Consistent>(core.flushPending(session))
                assertIs<RelaxationSolveOutcome.Indeterminate>(
                    core.solveRelaxation(
                        session,
                        partialConflictOnly = true,
                        requirePositiveMargin = true,
                        stop = stop,
                    ),
                )
            }

            session.popTo(0)
            core.retract(0)
            injectRejection = false
            val litA = Lit.make(checks + 1, true)
            val litB = Lit.make(checks + 2, true)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litA)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.LE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litA)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litB)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.GE, BigFraction.ONE, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litB)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = true, stop = stop),
            )
            assertEquals(
                setOf(Lit.make(checks + 1, false), Lit.make(checks + 2, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }

    @Test
    fun `complete check should recover interior point while backed off`() {
        var injectRejection = true
        val context = LpSolveContext(
            engineFactory = TrackingLpFactory { solver, allowance ->
                solver.resolveBounds(allowance)?.let { res ->
                    if (!injectRejection) {
                        res
                    } else {
                        FloatLpResult(
                            basis = Basis(IntArray(0), emptyArray()),
                            objective = 0.0,
                            duals = DoubleArray(res.duals.size) { 1.0 },
                            primal = DoubleArray(res.primal.size),
                            optimal = true,
                            exactState = res.exactState,
                        )
                    }
                }
            },
        )
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            solveContext = context,
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val w = core.addRealVariable()
            val warmup = STRICT_MARGIN_BOUND_BACKOFF_THRESHOLD + 2
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(warmup + 2))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.GE,
                        BigFraction.ONE,
                        true,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            for (step in 1..warmup) {
                val lit = Lit.make(step, true)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lit)))
                assertTrue(core.atLevel(session.decisionLevel))
                core.enqueueAssertion(
                    assertNotNull(
                        core.normalizeRelation(
                            listOf(realTerm(z, 1)),
                            LinearOp.LE,
                            BigFraction.ofLong((warmup + 2 - step).toLong()),
                            false,
                        ),
                    ),
                    SearchAtomPremise.Asserted(SearchDecision.Bool(lit)),
                    session.decisionLevel,
                )
                assertIs<ComponentResult.Consistent>(core.flushPending(session))
                assertIs<RelaxationSolveOutcome.Indeterminate>(
                    core.solveRelaxation(session, partialConflictOnly = true, requirePositiveMargin = true),
                )
            }

            session.popTo(0)
            core.retract(0)
            injectRejection = false
            val litC = Lit.make(warmup + 1, true)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litC)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.GE, BigFraction.ZERO, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litC)),
                session.decisionLevel,
            )
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.LE, BigFraction.ONE, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litC)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = true),
            )
            val wVal = solved.primal[core.realColumn(w)]
            assertTrue(solved.marginSatisfied && wVal > BigFraction.ZERO && wVal < BigFraction.ONE)
        }
    }

    @Test
    fun `complete check should finish within logical work allowance without repeating rejected bound escalation`() {
        var injectRejection = true
        var spentWork = 0L
        var workLimit = Long.MAX_VALUE
        val stop = ExecutionControl(Cancellation { spentWork >= workLimit })
        val context = LpSolveContext(
            engineFactory = TrackingLpFactory { solver, allowance ->
                solver.resolveBounds(allowance)?.let { res ->
                    if (!injectRejection) {
                        res
                    } else {
                        FloatLpResult(
                            basis = Basis(IntArray(0), emptyArray()),
                            objective = 0.0,
                            duals = DoubleArray(res.duals.size) { 1.0 },
                            primal = DoubleArray(res.primal.size) { if (it == 0) 0.0 else Double.NaN },
                            optimal = true,
                            exactState = res.exactState,
                        )
                    }
                }
            },
            refinementLimits = LpRefinementLimits(maxRounds = 0, maxCoordinates = 0),
        )
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            effort = { LpEffortProfile(continuation = ExactContinuationLimits(maxRows = 0, maxColumns = 0)) },
            solveContext = context,
            cancellation = stop,
            certificationObserver = object : LpCertificationObserver {
                override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                    if (cost is LpCertifierCost.Metered) spentWork += cost.work
                }

                override fun observeExactInput(accepted: Boolean) = Unit
                override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
                override fun observeBasisVerification(metrics: ExactBasisMetrics) {
                    spentWork += metrics.work
                }

                override fun observeContinuation(metrics: ExactContinuationMetrics) {
                    spentWork += metrics.work
                }
            },
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val w = core.addRealVariable()
            val checks = 16
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(checks + 4))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.GE,
                        BigFraction.ONE,
                        true,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = true, stop = stop),
            )
            val oneCompleteWork = spentWork
            assertTrue(oneCompleteWork > 0L)
            spentWork = 0L
            workLimit = oneCompleteWork * 12L

            for (step in 1..checks) {
                val lit = Lit.make(step, true)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lit)))
                assertTrue(core.atLevel(session.decisionLevel))
                core.enqueueAssertion(
                    assertNotNull(
                        core.normalizeRelation(
                            listOf(realTerm(z, 1)),
                            LinearOp.LE,
                            BigFraction.ofLong((checks + 2 - step).toLong()),
                            false,
                        ),
                    ),
                    SearchAtomPremise.Asserted(SearchDecision.Bool(lit)),
                    session.decisionLevel,
                )
                assertIs<ComponentResult.Consistent>(core.flushPending(session))
                assertIs<RelaxationSolveOutcome.Indeterminate>(
                    core.solveRelaxation(
                        session,
                        partialConflictOnly = false,
                        requirePositiveMargin = true,
                        stop = stop,
                    ),
                )
            }

            session.popTo(0)
            core.retract(0)
            injectRejection = false
            val litA = Lit.make(checks + 1, true)
            val litB = Lit.make(checks + 2, true)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litA)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.LE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litA)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litB)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.GE, BigFraction.ONE, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litB)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = true, stop = stop),
            )
            assertEquals(
                setOf(Lit.make(checks + 1, false), Lit.make(checks + 2, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }

    @Test
    fun `batched column additions should rebuild the installed LP once before the next LP operation`() {
        val factory = TrackingLpFactory()
        val context = LpSolveContext(engineFactory = factory)
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            solveContext = context,
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading, solveContext = { context }).use { core ->
            val x = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val y = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())
            core.addUnconditionalRow(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.LE,
                        BigFraction.ofLong(10),
                        false,
                    ),
                ),
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            assertIs<RelaxationSolveOutcome.Feasible>(core.solveRelaxation(session, requirePositiveMargin = false))
            val createdBeforeBatch = factory.created
            assertTrue(createdBeforeBatch >= 1)
            assertFalse(core.hasPendingColumns)

            val addedReals = List(8) { i ->
                core.addRealVariable(lower = BigFraction.ofLong(i.toLong()), upper = BigFraction.ofLong(i + 2L))
            }
            val addedInts = List(8) { i ->
                core.addIntVariable(lower = bigIntOf(i + 1L), upper = bigIntOf(i + 1L))
            }
            assertTrue(core.hasPendingColumns)
            assertEquals(createdBeforeBatch, factory.created)

            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            assertFalse(core.hasPendingColumns)
            assertEquals(createdBeforeBatch + 1, factory.created)

            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, requirePositiveMargin = false),
            )
            assertEquals(createdBeforeBatch + 1, factory.created)
            assertTrue(core.verifyPointAgainstAllActive(solved.primal))
            assertTrue(solved.primal[core.realColumn(x)] >= BigFraction.ZERO)
            for (i in addedReals.indices) {
                val rv = solved.primal[core.realColumn(addedReals[i])]
                assertTrue(rv >= BigFraction.ofLong(i.toLong()) && rv <= BigFraction.ofLong(i + 2L))
            }
            for (i in addedInts.indices) {
                assertEquals(BigFraction.ofLong(i + 1L), solved.primal[core.intColumn(addedInts[i])])
            }
        }
    }

    @Test
    fun `retracting a scope with pending columns should preserve scope rollback and retain new variables`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable(lower = BigFraction.ZERO)
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(2))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(1))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.LE, BigFraction.ofLong(2), false),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.LE,
                        BigFraction.ofLong(4),
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val z = core.addRealVariable(lower = BigFraction.ofLong(3), upper = BigFraction.ofLong(5))
            val w = core.addIntVariable(lower = bigIntOf(1), upper = bigIntOf(1))
            assertTrue(core.hasPendingColumns)
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(z, 1)), LinearOp.LE, BigFraction.ofLong(3), false),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            core.addUnconditionalRow(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(z, 1), SourceBoundTerm(SearchIntValue(w), BigFraction.MINUS_ONE)),
                        LinearOp.GE,
                        BigFraction.ofLong(3),
                        false,
                    ),
                ),
            )

            session.popTo(0)
            core.retract(0)
            assertTrue(core.hasPendingColumns)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertTrue(core.atLevel(1))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ofLong(10), false),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(1, true))),
                1,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            assertFalse(core.hasPendingColumns)

            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, requirePositiveMargin = false),
            )
            assertTrue(core.verifyPointAgainstAllActive(solved.primal))
            assertTrue(solved.primal[core.realColumn(x)] >= BigFraction.ofLong(10))
            assertEquals(BigFraction.ONE, solved.primal[core.intColumn(w)])
            val zv = solved.primal[core.realColumn(z)]
            assertTrue(zv >= BigFraction.ofLong(4) && zv <= BigFraction.ofLong(5))
        }
    }

    @Test
    fun `interleaved column additions with direct row assertions and queries should preserve shifted slack bounds`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(2))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(1))
            val sumRel = assertNotNull(
                core.normalizeRelation(
                    listOf(realTerm(x, 1), realTerm(y, 1)),
                    LinearOp.GE,
                    BigFraction.ofLong(5),
                    false,
                ),
            )
            core.enqueueAssertion(sumRel, SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))), 1)
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            core.addRealVariable(lower = BigFraction.ZERO)
            core.addIntVariable(lower = bigIntOf(0))
            assertTrue(core.hasPendingColumns)

            val derived = assertNotNull(
                core.disequalitySide(
                    ExactComparison(
                        sumRel.ordered,
                        BigFraction.ofLong(3),
                        LinearOp.NE,
                        strict = false,
                        hasReals = true,
                    ),
                ),
            )
            assertFalse(core.hasPendingColumns)
            assertEquals(LinearOp.GE, derived.direction)
            assertEquals(
                setOf(Lit.make(0, false)),
                assertNotNull(session.explainAtoms(derived.premise)).literals.toSet(),
            )

            val u = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val uCol = core.realColumn(u)
            val uPremise = SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(1, true)))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertTrue(core.atLevel(2))
            assertTrue(
                core.assertRow(
                    ExactRationalInequality(intArrayOf(uCol), listOf(BigFraction.ONE), BigFraction.ofLong(4)),
                    uPremise,
                ),
            )
            val entailed = assertNotNull(
                core.entailingPremise(
                    ExactRationalInequality(intArrayOf(uCol), listOf(BigFraction.ONE), BigFraction.ofLong(5)),
                ),
            )
            assertEquals(setOf(Lit.make(1, false)), assertNotNull(session.explainAtoms(entailed)).literals.toSet())

            core.addRealVariable(lower = BigFraction.ofLong(5), upper = BigFraction.ofLong(2))
            val conflict = assertIs<ComponentResult.Conflict>(core.solvePendingConflict(session))
            assertEquals(emptySet(), assertNotNull(conflict.explanation).literals.toSet())
        }
    }

    @Test
    fun `cancelled column batch flush should leave pending columns queued for a later uncancelled check`() {
        var cancelled = false
        val stop = ExecutionControl(Cancellation { cancelled })
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            cancellation = stop,
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ONE)
            val session = SearchSession(listOf(core.lp), cancellation = stop, atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            val y = core.addRealVariable(lower = BigFraction.ofLong(2), upper = BigFraction.ofLong(4))
            val z = core.addIntVariable(lower = bigIntOf(3), upper = bigIntOf(3))
            cancelled = true
            assertIs<ComponentResult.Indeterminate>(core.flushPending(session))
            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, requirePositiveMargin = false, stop = stop),
            )
            assertFalse(core.declined)
            assertTrue(core.hasPendingColumns)

            val w = core.addRealVariable(lower = BigFraction.ofLong(7), upper = BigFraction.ofLong(9))
            cancelled = false
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            assertFalse(core.hasPendingColumns)
            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, requirePositiveMargin = false, stop = stop),
            )
            assertTrue(core.verifyPointAgainstAllActive(solved.primal))
            val yv = solved.primal[core.realColumn(y)]
            val zv = solved.primal[core.intColumn(z)]
            val wv = solved.primal[core.realColumn(w)]
            assertTrue(yv >= BigFraction.ofLong(2) && yv <= BigFraction.ofLong(4))
            assertEquals(BigFraction.ofLong(3), zv)
            assertTrue(wv >= BigFraction.ofLong(7) && wv <= BigFraction.ofLong(9))
        }
    }

    @Test
    fun `partial relaxation should defer uncertified conflict to a complete exact check`() {
        val factory = persistentEngineFactory { request ->
            val delegate = RevisedSimplex(request.model, request.cancellation, pricing = request.pricing)
            object : PersistentLpSolver by delegate {
                override val infeasibleRay: DoubleArray? get() = null
                override val infeasibleBasis: Basis? get() = null
                override fun solve(warm: Basis?): FloatLpResult? = null
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null
                override fun continuationBasis(model: LpModel): Basis? =
                    if (model.m == 3 && model.n == 3) {
                        Basis(
                            intArrayOf(3, 4, 5),
                            arrayOf(
                                VarStatus.FREE,
                                VarStatus.FREE,
                                VarStatus.FREE,
                                VarStatus.BASIC,
                                VarStatus.BASIC,
                                VarStatus.BASIC,
                            ),
                        )
                    } else {
                        delegate.continuationBasis(model)
                    }
            }
        }
        val context = LpSolveContext(engineFactory = factory)
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            solveContext = context,
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.None, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(3))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            val litA = Lit.make(0, true)
            val litB = Lit.make(1, true)
            val litC = Lit.make(2, true)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litA)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.LE,
                        BigFraction.ONE,
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litA)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litB)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(y, 1), realTerm(z, 1)),
                        LinearOp.LE,
                        BigFraction.ONE,
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litB)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litC)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 2), realTerm(z, 1)),
                        LinearOp.GE,
                        BigFraction.ofLong(3),
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litC)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, partialConflictOnly = true, requirePositiveMargin = false),
            )

            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = false),
            )
            assertEquals(
                setOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }

    @Test
    fun `acceptsPoint matches full verification across multi-step assertions retractions and row appends`() {
        val lp = LpPropagator(object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        })
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val y = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val z = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(6))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            // Leading margin = 1/2, x = 2, y = 3, z = 4.
            val point = listOf(
                BigFraction.of(1L, 2L),
                BigFraction.ofLong(2),
                BigFraction.ofLong(3),
                BigFraction.ofLong(4),
            )
            val floatPoint = doubleArrayOf(0.5, 2.0, 3.0, 4.0)
            assertTrue(core.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertTrue(core.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

            // Push two levels and assert multiple bounds before rechecking.
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(1))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                1,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertTrue(core.atLevel(2))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.LE,
                        BigFraction.ofLong(6),
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(1, true))),
                2,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertTrue(core.verifyPointAgainstAllActive(point))
            assertTrue(core.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertTrue(core.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

            // Violate the point at level 3 via a newly appended slack row (y + z <= 6, whereas 3 + 4 = 7).
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertTrue(core.atLevel(3))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(y, 1), realTerm(z, 1)),
                        LinearOp.LE,
                        BigFraction.ofLong(6),
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(2, true))),
                3,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertFalse(core.verifyPointAgainstAllActive(point))
            assertFalse(core.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertFalse(core.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

            // Backtrack to level 2 and assert a sibling bound that the point satisfies.
            session.popTo(2)
            assertTrue(core.retract(2))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))
            assertTrue(core.atLevel(3))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(y, 1), realTerm(z, 1)),
                        LinearOp.GE,
                        BigFraction.ofLong(7),
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(3, true))),
                3,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertTrue(core.verifyPointAgainstAllActive(point))
            assertTrue(core.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertTrue(core.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

            // Push level 4 and violate with a strict inequality on the same slack row (y + z > 7).
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(4, true))))
            assertTrue(core.atLevel(4))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(y, 1), realTerm(z, 1)),
                        LinearOp.GE,
                        BigFraction.ofLong(7),
                        true,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(4, true))),
                4,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertFalse(core.verifyPointAgainstAllActive(point))
            assertFalse(core.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertFalse(core.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

            // Backtrack to level 1 and assert a different slack row; point must be accepted again.
            session.popTo(1)
            assertTrue(core.retract(1))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(5, true))))
            assertTrue(core.atLevel(2))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(z, 1)),
                        LinearOp.LE,
                        BigFraction.ofLong(6),
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(5, true))),
                2,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertTrue(core.verifyPointAgainstAllActive(point))
            assertTrue(core.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertTrue(core.acceptsFloatPoint(floatPoint, ExecutionControl.Never))
        }
    }
}
