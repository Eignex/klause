package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IncrementalLiraCoreColumnsTest {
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
    fun `rows of one flush should rebuild the installed LP once`() {
        val factory = TrackingLpFactory()
        val context = LpSolveContext(engineFactory = factory)
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            solveContext = context,
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading, solveContext = { context }).use { core ->
            val x = List(6) { core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10)) }
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())
            val createdBeforeRows = factory.created
            for (i in 1 until x.size) {
                val sum = listOf(realTerm(x[i - 1], 1), realTerm(x[i], 1))
                core.addUnconditionalRow(
                    assertNotNull(core.normalizeRelation(sum, LinearOp.GE, BigFraction.ofLong(i.toLong()), true)),
                )
            }

            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertTrue(factory.created <= createdBeforeRows + 1)
            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, requirePositiveMargin = true),
            )
            assertTrue(core.verifyPointAgainstAllActive(solved.primal))
        }
    }

    @Test
    fun `rows of a cancelled flush should be defined again by the next one`() {
        var cancelled = false
        val stop = ExecutionControl(Cancellation { cancelled })
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            cancellation = stop,
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading).use { core ->
            val x = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val y = core.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ofLong(10))
            val session = SearchSession(listOf(core.lp), cancellation = stop, atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())
            val sum = listOf(realTerm(x, 1), realTerm(y, 1))
            core.addUnconditionalRow(
                assertNotNull(core.normalizeRelation(sum, LinearOp.GE, BigFraction.ofLong(15), strict = false)),
            )
            cancelled = true
            assertIs<ComponentResult.Indeterminate>(core.flushPending(session))
            cancelled = false

            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, requirePositiveMargin = false, stop = stop),
            )
            assertTrue(solved.primal[core.realColumn(x)] + solved.primal[core.realColumn(y)] >= BigFraction.ofLong(15))
        }
    }
}
