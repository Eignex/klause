package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.exactForm
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class QfLraSystemTest {
    @Test
    fun `mixed source atoms should preserve typed coordinates in a shared term`() {
        val source = realProblem(
            intBounds = IntBounds.fromModelBounds(longArrayOf(-10L, -10L), longArrayOf(10L, 10L), null, null),
            realLower = doubleArrayOf(-10.0, -10.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        for (upper in listOf(true, false)) {
            withInstalledSystem(source) { lp, system ->
                assertTrue(system.assertRow(row(listOf(1, 2, 3, 4), 20), axiom))
                val atom = assertNotNull(SourceBoundAtom.side(listOf(
                    SourceBoundTerm(SearchRealValue(1), BigFraction.ofLong(2L)),
                    SourceBoundTerm(SearchIntValue(0), BigFraction.ofLong(3L)),
                    SourceBoundTerm(SearchRealValue(0), BigFraction.ONE),
                    SourceBoundTerm(SearchIntValue(1), BigFraction.ofLong(4L)),
                ), BigFraction.ofLong(10L), upper))

                assertTrue(system.assertAtom(atom, axiom))

                val point = assertNotNull(assertNotNull(lp.solve()).exactPrimal)
                val activity = point[0] + BigFraction.ofLong(2L) * point[1] +
                    BigFraction.ofLong(3L) * point[2] + BigFraction.ofLong(4L) * point[3]
                assertTrue(if (upper) activity <= BigFraction.ofLong(10L) else activity >= BigFraction.ofLong(10L))
                assertEquals(1, assertNotNull(lp.state).model.m)
            }
        }
    }

    @Test
    fun `out of range source atom coordinates should leave the state intact`() {
        withInstalledSystem { lp, system ->
            val before = lp.state
            val atom = assertNotNull(SourceBoundAtom.side(
                listOf(SourceBoundTerm(SearchRealValue(2), BigFraction.ONE)), BigFraction.ZERO, true,
            ))

            assertFalse(system.assertAtom(atom, axiom))

            assertSame(before, lp.state)
        }
    }

    @Test
    fun `a strict integer row should exclude the fractions before its next integer`() {
        val factor = Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(-10L), longArrayOf(10L), null, null),
            factors = arrayOf(factor),
        )
        val form = factor.linearRows.single().exactForm(0)
        withInstalledSystem(source) { _, system ->
            assertTrue(system.assertComparison(form.comparison(false) { false }, null, axiom))

            assertFalse(system.acceptsPoint(listOf(BigFraction.of(1L, 2L)), ExecutionControl.Never))
            assertTrue(system.acceptsPoint(listOf(BigFraction.ONE), ExecutionControl.Never))
        }
    }

    @Test
    fun `affine input sides should omit bounds on direct source columns`() {
        val factor = reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0)
        val source = source().withFactors(arrayOf(factor))
        val form = factor.linearRows.single().exactForm(2)
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            val system = LiveQfLraSystem(source, lp, listOf(listOf(form)))
            assertTrue(system.install())
            val comparison = form.comparison(true) { false }
            assertTrue(system.assertComparison(comparison, null, premise(0)))

            val sides = system.affineInputSides(comparison, ExecutionControl.Never)

            assertEquals(listOf(null, null), sides)
        }
    }

    @Test
    fun `affine input sides should follow strict bounds across sibling scopes`() {
        val factors = Array<Factor>(2) { guard ->
            Linear.reified(Lit.make(guard, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
                doubleArrayOf(1.0, -1.0), LinearOp.LE, (guard + 1).toDouble(), guard == 1)
        }
        val source = source().withFactors(factors)
        val forms = factors.map { listOf(it.linearRows.single().exactForm(2)) }
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            val system = LiveQfLraSystem(source, lp, forms)
            assertTrue(system.install())
            val session = initializedSession(lp)
            val first = forms[0][0].comparison(true) { false }
            assertEquals(listOf(null, null), system.affineInputSides(first, ExecutionControl.Never))
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            assertTrue(system.assertComparison(first, null, premise(0)))
            repeat(2) {
                assertEquals(listOf(null, PartialLinearSide(BigFraction.ONE, false)),
                    system.affineInputSides(first, ExecutionControl.Never))
            }
            session.popTo(0)
            assertEquals(listOf(null, null), system.affineInputSides(first, ExecutionControl.Never))
            session.push(SearchDecision.Bool(Lit.make(1, true)))
            val sibling = forms[1][0].comparison(true) { false }

            assertTrue(system.assertComparison(sibling, null, premise(1)))

            assertEquals(listOf(null, PartialLinearSide(BigFraction.ofLong(2), true)),
                system.affineInputSides(sibling, ExecutionControl.Never))
            assertNull(system.affineInputSides(sibling, ExecutionControl { true }))
        }
    }

    @Test
    fun `shared strict terms should retain source thresholds across retraction`() {
        for (op in listOf(LinearOp.LE, LinearOp.GE)) {
            val factors = Array<Factor>(2) { guard ->
                Linear.reified(Lit.make(guard, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
                    doubleArrayOf(1.0, -1.0), op, guard.toDouble(), true)
            }
            val source = source().withFactors(factors)
            val forms = factors.map { listOf(it.linearRows.single().exactForm(2)) }
            LpPropagator(object : LpSearchPolicy {}).use { lp ->
                val system = LiveQfLraSystem(source, lp, forms, strictMargin = true)
                assertTrue(system.install())
                val session = initializedSession(lp)
                session.push(SearchDecision.Bool(Lit.make(0, true)))
                assertTrue(system.assertComparison(forms[0][0].comparison(true) { false }, null, premise(0)))
                val expected = if (op == LinearOp.GE) BigFraction.ONE else BigFraction.MINUS_ONE
                val point = listOf(expected, BigFraction.ZERO, BigFraction.ONE)
                assertTrue(system.acceptsPoint(point, ExecutionControl.Never))
                session.popTo(0)
                session.push(SearchDecision.Bool(Lit.make(1, true)))

                assertTrue(system.assertComparison(forms[1][0].comparison(true) { false }, null, premise(1)))

                val shifted = listOf(expected + BigFraction.ONE, BigFraction.ZERO, BigFraction.ONE)
                assertTrue(system.acceptsPoint(shifted, ExecutionControl.Never))
                val rejected = listOf(BigFraction.ONE, BigFraction.ZERO, BigFraction.ONE)
                assertFalse(system.acceptsPoint(rejected, ExecutionControl.Never))
            }
        }
    }

    @Test
    fun `retained affine points should reject tightening across checked and unchecked states`() {
        for (skipState in listOf(false, true)) {
            withInstalledSystem { _, system ->
                val point = listOf(BigFraction.ZERO, BigFraction.ZERO)
                assertTrue(system.assertRow(row(listOf(1, -1), 1), axiom))
                assertTrue(system.acceptsPoint(point, ExecutionControl.Never))

                assertTrue(system.assertRow(row(listOf(1, -1), -1), axiom))
                if (skipState) assertTrue(system.assertRow(row(listOf(1, 0), 1), axiom))

                assertFalse(system.acceptsPoint(point, ExecutionControl.Never))
            }
        }
    }

    @Test
    fun `retained affine values should follow changes to a supplied point`() {
        withInstalledSystem { _, system ->
            assertTrue(system.assertRow(row(listOf(1, -1), -1), axiom))
            val point = mutableListOf(BigFraction.ZERO, BigFraction.ONE)
            assertTrue(system.acceptsPoint(point, ExecutionControl.Never))

            point[1] = BigFraction.ZERO

            assertFalse(system.acceptsPoint(point, ExecutionControl.Never))
        }
    }

    @Test
    fun `retained points should follow strict affine bounds and their retraction`() {
        val factor = Linear.reified(Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
            doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0, true)
        val source = source().withFactors(arrayOf(factor))
        val form = factor.linearRows.single().exactForm(2)
        withInstalledSystem(source) { lp, system ->
            val session = initializedSession(lp)
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            assertTrue(system.assertComparison(form.comparison(true) { false }, null, premise(0)))
            val boundary = listOf(BigFraction.ZERO, BigFraction.ZERO)
            val interior = listOf(BigFraction.ZERO, BigFraction.ONE)

            assertFalse(system.acceptsPoint(boundary, ExecutionControl.Never))
            assertTrue(system.acceptsPoint(interior, ExecutionControl.Never))
            session.popTo(0)
            assertTrue(system.acceptsPoint(boundary, ExecutionControl.Never))
            session.push(SearchDecision.Bool(Lit.make(0, false)))
            assertTrue(system.assertComparison(form.comparison(false) { false }, null,
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, false)))))
            assertFalse(system.acceptsPoint(interior, ExecutionControl.Never))
            assertTrue(system.acceptsPoint(boundary, ExecutionControl.Never))
        }
    }

    @Test
    fun `repeated and weaker rows should preserve the active bound and its premise`() {
        for (upper in listOf(false, true)) {
            withInstalledSystem { lp, system ->
                val session = initializedSession(lp)
                session.push(SearchDecision.Bool(Lit.make(0, true)))
                val coefficients = if (upper) listOf(1, 2) else listOf(-1, -2)
                val strong = row(coefficients, if (upper) 3 else -3)
                assertTrue(system.assertRow(strong, premise(0)))
                session.push(SearchDecision.Bool(Lit.make(1, true)))
                val edits = assertNotNull(lp.metrics).editAttempts

                repeat(3) {
                    assertTrue(system.assertRow(strong, premise(1)))
                    assertTrue(system.assertRow(row(coefficients, if (upper) 4 else -2), premise(1)))
                }

                assertEquals(edits, assertNotNull(lp.metrics).editAttempts)
                val active = assertNotNull(lp.state?.activeSide(2, upper))
                assertEquals(BigFraction.ofLong(3), active.side.number.value)
                assertEquals(
                    listOf(Lit.make(0, false)),
                    assertNotNull(session.explainAtoms(lp.boundPremise(active.witness))).literals.toList(),
                )
            }
        }
    }

    @Test
    fun `a weaker row should be asserted after rollback removes its stronger sibling`() {
        withInstalledSystem { lp, system ->
            val session = initializedSession(lp)
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            assertTrue(system.assertRow(row(listOf(1, 2), 2), premise(0)))
            session.push(SearchDecision.Bool(Lit.make(1, true)))
            assertTrue(system.assertRow(row(listOf(1, 2), 3), premise(1)))
            session.popTo(0)
            session.push(SearchDecision.Bool(Lit.make(1, true)))

            assertTrue(system.assertRow(row(listOf(1, 2), 3), premise(1)))

            val active = assertNotNull(lp.state?.activeSide(2, true))
            assertEquals(BigFraction.ofLong(3), active.side.number.value)
            assertEquals(
                listOf(Lit.make(1, false)),
                assertNotNull(session.explainAtoms(lp.boundPremise(active.witness))).literals.toList(),
            )
        }
    }

    @Test
    fun `a strict row should strengthen an equal nonstrict bound on either side`() {
        for (upper in listOf(false, true)) {
            withInstalledSystem { lp, system ->
                assertTrue(lp.atLevel(1))
                val plain = row(if (upper) listOf(1) else listOf(-1), if (upper) 3 else -3)
                assertTrue(system.assertRow(plain, axiom))
                val strict = ExactRationalInequality(plain.columns, plain.coefficients, plain.rhs, strict = true)

                assertTrue(system.assertRow(strict, axiom))
                assertTrue(system.assertRow(plain, axiom))

                assertTrue(assertNotNull(lp.state?.activeSide(0, upper)).side.strict)
                assertTrue(lp.atLevel(0))
                assertNull(lp.state?.activeSide(0, upper))
            }
        }
    }

    @Test
    fun `prepared comparisons should match fresh rows for every relation and complement`() {
        for (op in LinearOp.entries) {
            val factor = realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), op, 3.0)
            val source = source().withFactors(arrayOf(factor))
            val form = factor.linearRows.single().exactForm(2)
            for (truth in listOf(false, true)) {
                val comparison = form.comparison(truth) { false }
                val directions = if (comparison.op == LinearOp.NE) listOf(LinearOp.LE, LinearOp.GE) else listOf(null)
                for (direction in directions) {
                    LpPropagator(object : LpSearchPolicy {}).use { retained ->
                        LpPropagator(object : LpSearchPolicy {}).use { fresh ->
                            val prepared = LiveQfLraSystem(source, retained, listOf(listOf(form)))
                            val rebuilt = LiveQfLraSystem(source, fresh)
                            assertTrue(prepared.install())
                            assertTrue(rebuilt.install())
                            val rows = ArrayList<ExactRationalInequality>()
                            comparison.rowsInto(rows, direction)

                            repeat(2) { assertTrue(prepared.assertComparison(comparison, direction, axiom)) }
                            for (row in rows) assertTrue(rebuilt.assertRow(row, axiom))

                            val actual = assertNotNull(retained.state).model
                            val expected = assertNotNull(fresh.state).model
                            assertEquals(expected.numVars, actual.numVars)
                            for (column in 0 until expected.numVars) {
                                assertEquals(expected.column(column).bounds, actual.column(column).bounds)
                            }
                        }
                    }
                }
            }
        }
    }

    @Test
    fun `registered negative rational sides should reuse a term across sibling scopes`() {
        withInstalledSystem { lp, system ->
            val session = SearchSession(listOf(lp), atoms = SearchAtomRegistry(0))
            session.initialize()
            val third = BigFraction.ofLong(3).reciprocal().negated()
            val atom = assertNotNull(
                SourceBoundAtom.rationalSplit(
                    session,
                    listOf(
                        SourceBoundTerm(SearchRealValue(0), third),
                        SourceBoundTerm(SearchRealValue(1), third * BigFraction.ofLong(2)),
                    ),
                    BigFraction.MINUS_ONE,
                ),
            )
            assertTrue(system.assertRow(row(listOf(1, 2), 2), axiom))
            for (side in listOf(atom.positive, atom.negative)) {
                session.popTo(0)
                session.push(SearchDecision.Theory(side))
                val asserted = SearchAtomPremise.Asserted(SearchDecision.Theory(side))
                assertTrue(system.assertAtom(side.payload as SourceBoundAtom, asserted))
                val expected = if (side == atom.positive) LpVerdict.INFEASIBLE else LpVerdict.ATTAINED_OPTIMUM
                assertEquals(expected, assertNotNull(lp.solve()).verdict)
            }
            assertEquals(1, assertNotNull(lp.state).model.m)
        }
    }

    @Test
    fun `signed rational atoms should share a definition while preserving distinct bounds`() {
        withInstalledSystem { lp, system ->
            val session = initializedSession(lp)
            assertTrue(system.assertRow(row(listOf(2, 4), 6), axiom))
            assertTrue(lp.atLevel(1))
            assertTrue(system.assertRow(row(listOf(-3, -6), -12), axiom))

            assertEquals(1, assertNotNull(lp.state).model.m)
            assertEquals(LpVerdict.INFEASIBLE, assertNotNull(lp.solve()).verdict)
            assertTrue(lp.atLevel(0))
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, assertNotNull(lp.solve()).verdict)
            assertEquals(1, assertNotNull(lp.state).model.m)
        }
    }

    @Test
    fun `constant strict bounds should retain source premises for exact completion`() {
        for (strict in listOf(false, true)) {
            withInstalledSystem { lp, system ->
                val session = initializedSession(lp)
                session.publish(SearchDecision.Bool(Lit.make(0, true)))
                val constant = ExactRationalInequality(intArrayOf(), emptyList(), BigFraction.ZERO, strict)
                assertTrue(system.assertRow(constant, premise(0)))

                val result = assertNotNull(lp.solve())

                if (strict) {
                    assertNull(result.exactPrimal)
                } else {
                    assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
                }
                val active = assertNotNull(lp.state?.activeSide(2, true))
                assertEquals(strict, active.side.strict)
                assertEquals(
                    listOf(Lit.make(0, false)),
                    assertNotNull(session.explainAtoms(lp.boundPremise(active.witness))).literals.toList(),
                )
            }
        }
    }

    @Test
    fun `strict margin system should enforce guarded strict rows only when asserted`() {
        val factors = arrayOf<Factor>(
            Linear.reified(
                Lit.make(0, true),
                intArrayOf(),
                doubleArrayOf(),
                intArrayOf(0, 1),
                doubleArrayOf(1.0, 1.0),
                LinearOp.LE,
                0.0,
                strict = true,
            ),
            Linear.reified(
                Lit.make(1, true),
                intArrayOf(),
                doubleArrayOf(),
                intArrayOf(0, 1),
                doubleArrayOf(1.0, 1.0),
                LinearOp.GE,
                0.0,
                strict = true,
            ),
        )
        val source = source().withFactors(factors)
        val forms = factors.map { listOf(it.linearRows.single().exactForm(2)) }
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            val system = LiveQfLraSystem(source, lp, forms, strictMargin = true)
            assertTrue(system.install())
            val session = initializedSession(lp)

            assertIs<RelaxationSolveOutcome.Feasible>(
                system.core.solveRelaxation(context = session, requirePositiveMargin = false),
            )

            session.push(SearchDecision.Bool(Lit.make(0, true)))
            assertTrue(system.assertComparison(forms[0][0].comparison(true) { false }, null, premise(0)))
            val afterFirst = assertIs<RelaxationSolveOutcome.Feasible>(
                system.core.solveRelaxation(context = session, requirePositiveMargin = true),
            )
            assertTrue(afterFirst.marginSatisfied)
            assertTrue(afterFirst.primal[0] + afterFirst.primal[1] < BigFraction.ZERO)

            session.push(SearchDecision.Bool(Lit.make(1, true)))
            assertTrue(system.assertComparison(forms[1][0].comparison(true) { false }, null, premise(1)))
            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                system.core.solveRelaxation(context = session, requirePositiveMargin = true),
            )
            assertEquals(
                setOf(Lit.make(0, false), Lit.make(1, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }
}
