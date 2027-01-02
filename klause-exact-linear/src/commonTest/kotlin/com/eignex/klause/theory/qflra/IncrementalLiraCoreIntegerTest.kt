package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.declinedReconstruction
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.realTerm
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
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
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class IncrementalLiraCoreIntegerTest {
    @Test
    fun `incremental core lattice reduction should explain unbounded integer parity contradictions`() {
        val lp = LpPropagator(DeferredAssertions)
        IncrementalLiraCore(lp = lp).use { core ->
            val x = core.addIntVariable()
            val y = core.addIntVariable()
            val z = core.addIntVariable()
            val session = core.startSession(2)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            core.decide(session, Lit.make(1, true))
            core.assertRelation(
                session,
                Lit.make(0, true),
                listOf(
                    SourceBoundTerm(SearchIntValue(x), BigFraction.ONE),
                    SourceBoundTerm(SearchIntValue(y), BigFraction.ofLong(-2)),
                ),
                LinearOp.EQ,
                BigFraction.ZERO,
            )
            core.assertRelation(
                session,
                Lit.make(1, true),
                listOf(
                    SourceBoundTerm(SearchIntValue(x), BigFraction.ONE),
                    SourceBoundTerm(SearchIntValue(z), BigFraction.ofLong(2)),
                ),
                LinearOp.EQ,
                BigFraction.ONE,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val outcome = assertIs<LatticeReductionOutcome.Infeasible>(
                core.tryLatticeReduction(session, splits = true, ExecutionControl.Never),
            )
            val explanation = assertNotNull(outcome.explanation)
            assertEquals(setOf(Lit.make(0, false), Lit.make(1, false)), explanation.literals.toSet())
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
    fun `cooled down tableau GMI gate should skip separation on the next fractional point`() {
        IncrementalLiraCore(lp = LpPropagator(DeferredAssertions)).use { core ->
            val vars = IntArray(4) { core.addIntVariable() }
            val session = core.startSession(1)
            val guard = Lit.make(0, true)
            core.decide(session, guard)
            for (pair in listOf(0 to 1, 2 to 3)) {
                val a = SourceBoundTerm(SearchIntValue(vars[pair.first]), BigFraction.ofLong(4))
                val b = SourceBoundTerm(SearchIntValue(vars[pair.second]), BigFraction.ONE)
                val negB = SourceBoundTerm(SearchIntValue(vars[pair.second]), BigFraction.MINUS_ONE)
                core.assertRelation(session, guard, listOf(a, b), LinearOp.GE, BigFraction.ONE)
                core.assertRelation(session, guard, listOf(a, negB), LinearOp.GE, BigFraction.ONE)
            }
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            val point = assertIs<RelaxationSolveOutcome.Feasible>(core.solveRelaxation(session)).primal

            fun gmiWork(candidate: List<BigFraction>): Long {
                var work = 0L
                core.candidatePoint = candidate
                val control = ExecutionControl(accounting = WorkMeter { work += it })
                assertNull(core.tryTableauGmi(session, candidate, control))
                return work
            }
            val skippedWork = gmiWork(List(point.size) { BigFraction.ZERO })
            val firstWork = gmiWork(point)
            val secondWork = gmiWork(point)

            assertTrue(firstWork > skippedWork)
            assertEquals(skippedWork, secondWork)
        }
    }
}
