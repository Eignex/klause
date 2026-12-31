package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.ExactComparison
import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IncrementalLiraCoreTest {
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
            assertTrue(core.points.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertTrue(core.points.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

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
            assertTrue(core.points.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertTrue(core.points.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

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
            assertFalse(core.points.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertFalse(core.points.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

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
            assertTrue(core.points.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertTrue(core.points.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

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
            assertFalse(core.points.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertFalse(core.points.acceptsFloatPoint(floatPoint, ExecutionControl.Never))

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
            assertTrue(core.points.acceptsPoint(point, ExecutionControl.Never, immutable = true))
            assertTrue(core.points.acceptsFloatPoint(floatPoint, ExecutionControl.Never))
        }
    }
}
