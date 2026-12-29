package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.exactForm
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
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

class QfLraSystemSourceRowTest {
    @Test
    fun `batched source sides should keep strict strengthening premises and retract with their scope`() {
        for (upper in listOf(false, true)) {
            withInstalledSystem { lp, system ->
                val session = initializedSession(lp)
                session.push(SearchDecision.Bool(Lit.make(0, true)))
                session.publish(SearchDecision.Bool(Lit.make(1, true)))
                val op = if (upper) LinearOp.LE else LinearOp.GE
                val comparisons = listOf(false, true, false).mapIndexed { index, strict ->
                    PremisedSmtComparison(ExactComparison(mapOf(0 to BigFraction.ONE), BigFraction.ONE,
                        op, strict, hasReals = true), premise(if (index == 1) 1 else 0))
                }
                val committed = ArrayList<Int>()

                assertTrue(system.assertComparisons(comparisons, ExecutionControl.Never, committed::add))

                assertEquals(listOf(0, 1, 2), committed)
                val active = assertNotNull(lp.state?.activeSide(0, upper))
                assertTrue(active.side.strict)
                assertEquals(listOf(Lit.make(1, false)),
                    assertNotNull(session.explainAtoms(lp.boundPremise(active.witness))).literals.toList())
                session.popTo(0)
                assertNull(lp.state?.activeSide(0, upper))
            }
        }
    }

    @Test
    fun `a conflicting source batch should commit only fully asserted comparisons`() {
        withInstalledSystem { lp, system ->
            val session = initializedSession(lp)
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            session.publish(SearchDecision.Bool(Lit.make(1, true)))
            val comparisons = listOf(
                PremisedSmtComparison(ExactComparison(mapOf(0 to BigFraction.ONE), BigFraction.ONE,
                    LinearOp.GE, false, true), premise(0)),
                PremisedSmtComparison(ExactComparison(mapOf(0 to BigFraction.ONE), BigFraction.ZERO,
                    LinearOp.EQ, false, true), premise(1)),
                PremisedSmtComparison(ExactComparison(mapOf(1 to BigFraction.ONE), BigFraction.ONE,
                    LinearOp.LE, false, true), axiom),
            )
            val committed = ArrayList<Int>()

            assertTrue(system.assertComparisons(comparisons, ExecutionControl.Never, committed::add))

            assertEquals(listOf(0), committed)
            assertNull(lp.state?.activeSide(1, true))
            val conflict = assertIs<ComponentResult.Conflict>(lp.propagate(session))
            assertEquals((0..1).map { Lit.make(it, false) }, assertNotNull(conflict.explanation).literals.sorted())
        }
    }

    @Test
    fun `a declined source batch should publish no bounds witnesses or row completions`() {
        var armed = false
        var stopped = false
        LpPropagator(object : LpSearchPolicy {}, cancellation = ExecutionControl { stopped }, onEdit = {
            if (armed) {
                stopped = true
            }
        }).use { lp ->
            val system = LiveQfLraSystem(source(), lp)
            assertTrue(system.install())
            assertTrue(lp.atLevel(1))
            val before = lp.state
            val comparisons = listOf(LinearOp.LE, LinearOp.GE).map {
                PremisedSmtComparison(ExactComparison(mapOf(0 to BigFraction.ONE), BigFraction.ONE,
                    it, false, true), axiom)
            }
            val committed = ArrayList<Int>()
            armed = true

            assertFalse(system.assertComparisons(comparisons, ExecutionControl.Never, committed::add))

            assertSame(before, lp.state)
            assertTrue(committed.isEmpty())
            assertEquals(SearchAtomPremise.Unavailable, lp.boundPremise(0))
            armed = false
            stopped = false
            assertTrue(system.assertComparisons(comparisons, ExecutionControl.Never, committed::add))
            assertEquals(listOf(0, 1), committed)
            assertEquals(BigFraction.ONE, assertNotNull(lp.state?.activeSide(0, false)).side.number.value)
            assertEquals(BigFraction.ONE, assertNotNull(lp.state?.activeSide(0, true)).side.number.value)
        }
    }

    @Test
    fun `a refused definition should retain the committed source prefix across sibling retries`() {
        withInstalledSystem(maxRows = 0) { lp, system ->
            assertTrue(lp.atLevel(1))
            val comparisons = listOf(
                PremisedSmtComparison(ExactComparison(mapOf(0 to BigFraction.ONE), BigFraction.ONE,
                    LinearOp.LE, false, true), axiom),
                PremisedSmtComparison(ExactComparison(
                    mapOf(0 to BigFraction.ONE, 1 to BigFraction.ONE), BigFraction.ONE,
                    LinearOp.LE, false, true), axiom),
            )
            val committed = ArrayList<Int>()

            assertFalse(system.assertComparisons(comparisons, ExecutionControl.Never, committed::add))

            assertEquals(listOf(0), committed)
            assertEquals(BigFraction.ONE, assertNotNull(lp.state?.activeSide(0, true)).side.number.value)
            assertEquals(0, assertNotNull(lp.state).model.m)
            assertTrue(lp.atLevel(0))
            assertTrue(lp.atLevel(1))
            committed.clear()
            assertFalse(system.assertComparisons(comparisons, ExecutionControl.Never, committed::add))
            assertEquals(listOf(0), committed)
            assertEquals(0, assertNotNull(lp.state).model.m)
            assertEquals(BigFraction.ONE, assertNotNull(lp.state?.activeSide(0, true)).side.number.value)
        }
    }

    @Test
    fun `root source comparisons should substitute an earlier equality before preparing later rows`() {
        withInstalledSystem { lp, system ->
            val session = initializedSession(lp)
            for (variable in 0..1) session.publish(SearchDecision.Bool(Lit.make(variable, true)))
            val comparisons = listOf(
                PremisedSmtComparison(ExactComparison(mapOf(0 to BigFraction.ONE), BigFraction.ONE,
                    LinearOp.EQ, false, true), premise(0)),
                PremisedSmtComparison(ExactComparison(
                    mapOf(0 to BigFraction.ONE, 1 to BigFraction.ONE), BigFraction.ONE,
                    LinearOp.LE, false, true), premise(1)),
            )
            val committed = ArrayList<Int>()

            assertTrue(system.assertComparisons(comparisons, ExecutionControl.Never, committed::add))

            assertEquals(listOf(0, 1), committed)
            assertEquals(0, assertNotNull(lp.state).model.m)
            val active = assertNotNull(lp.state?.activeSide(1, true))
            assertEquals(BigFraction.ZERO, active.side.number.value)
            assertEquals((0..1).map { Lit.make(it, false) },
                assertNotNull(session.explainAtoms(lp.boundPremise(active.witness))).literals.sorted())
        }
    }

    @Test
    fun `cancellation during source staging should discard the whole pending batch`() {
        withInstalledSystem { lp, system ->
            assertTrue(lp.atLevel(1))
            val before = lp.state
            val comparisons = (0..1).map { column ->
                PremisedSmtComparison(ExactComparison(mapOf(column to BigFraction.ONE), BigFraction.ONE,
                    LinearOp.LE, false, true), axiom)
            }
            val committed = ArrayList<Int>()
            var polls = 0

            assertFalse(system.assertComparisons(comparisons, ExecutionControl { ++polls >= 4 }, committed::add))

            assertSame(before, lp.state)
            assertTrue(committed.isEmpty())
            assertEquals(SearchAtomPremise.Unavailable, lp.boundPremise(0))
        }
    }

    @Test
    fun `batched equalities should preserve wide exact endpoints on both sides`() {
        withInstalledSystem { lp, system ->
            assertTrue(lp.atLevel(1))
            val value = BigFraction.ofLong(9007199254740993L)
            val committed = ArrayList<Int>()

            assertTrue(system.assertComparisons(listOf(PremisedSmtComparison(
                ExactComparison(mapOf(0 to BigFraction.ONE), value, LinearOp.EQ, false, true), axiom,
            )), ExecutionControl.Never, committed::add))

            assertEquals(listOf(0), committed)
            for (upper in listOf(false, true)) {
                assertEquals(value, assertNotNull(lp.state?.activeSide(0, upper)).side.number.value)
            }
        }
    }

    @Test
    fun `sparse shared definitions should preserve exact source equalities`() {
        val factors = arrayOf<Factor>(
            realRow(intArrayOf(0, 2), doubleArrayOf(0.5, -1.5), LinearOp.EQ, -2.0),
            realRow(intArrayOf(2, 3), doubleArrayOf(2.0, 1.0), LinearOp.EQ, 1.0),
            realRow(intArrayOf(0, 3), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 4.5),
        )
        val source = realProblem(
            *factors,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            realLower = DoubleArray(4) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(4) { Double.POSITIVE_INFINITY },
        )
        withInstalledSystem(source) { lp, system ->
            for (factor in factors) {
                val comparison = factor.linearRows.single().exactForm(4).comparison(true) { false }
                assertTrue(system.assertComparison(comparison, null, axiom))
            }

            val result = assertNotNull(lp.solve())

            assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
            val point = assertNotNull(result.exactPrimal)
            assertEquals(BigFraction.ofDouble(18.5), point[0])
            assertEquals(BigFraction.ofDouble(7.5), point[2])
            assertEquals(BigFraction.ofLong(-14), point[3])
        }
    }

    @Test
    fun `a root fixing should bypass cached normalization and retain both fixing premises`() {
        val factor = realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.LE, 3.0)
        val source = source().withFactors(arrayOf(factor))
        val form = factor.linearRows.single().exactForm(2)
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            val system = LiveQfLraSystem(source, lp, listOf(listOf(form)))
            assertTrue(system.install())
            val session = initializedSession(lp)
            for (variable in 0..2) session.publish(SearchDecision.Bool(Lit.make(variable, true)))
            val comparison = form.comparison(true) { false }
            assertTrue(system.assertComparison(comparison, null, premise(0)))
            assertTrue(lp.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2)), premise(1)))
            assertTrue(lp.assertBound(0, true, ExactLpSide(ExactLpNumber.of(2)), premise(2)))

            assertTrue(system.assertComparison(comparison, null, premise(0)))

            val active = assertNotNull(lp.state?.activeSide(1, true))
            assertEquals(BigFraction.ONE, active.side.number.value)
            assertEquals(
                (0..2).map { Lit.make(it, false) },
                assertNotNull(session.explainAtoms(lp.boundPremise(active.witness))).literals.sorted(),
            )
        }
    }

    @Test
    fun `declined definition appends should not publish a column mapping`() {
        withInstalledSystem(maxRows = 0) { lp, system ->
            repeat(2) { assertFalse(system.assertRow(row(listOf(1, 1), 1), axiom)) }

            assertEquals(0, assertNotNull(lp.state).model.m)
            assertTrue(system.assertRow(row(listOf(2), 2), axiom))
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, assertNotNull(lp.solve()).verdict)
        }
    }

    @Test
    fun `root substitution should keep both conditional fixing premises`() {
        withInstalledSystem { lp, system ->
            val session = initializedSession(lp)
            for (variable in 0..3) session.publish(SearchDecision.Bool(Lit.make(variable, true)))
            assertTrue(lp.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2)), premise(0)))
            assertTrue(lp.assertBound(0, true, ExactLpSide(ExactLpNumber.of(2)), premise(1)))
            assertTrue(system.assertRow(row(listOf(1, 1), 3), premise(2)))
            assertEquals(0, assertNotNull(lp.state).model.m)
            assertEquals(BigFraction.ONE, assertNotNull(lp.state?.activeSide(1, true)).side.number.value)
            assertTrue(
                system.assertRow(
                    ExactRationalInequality(intArrayOf(1), listOf(BigFraction.MINUS_ONE), BigFraction.ofLong(-2)),
                    premise(3),
                ),
            )

            val conflict = assertIs<ComponentResult.Conflict>(lp.propagate(session))

            assertEquals((0..3).map { Lit.make(it, false) }, assertNotNull(conflict.explanation).literals.sorted())
        }
    }

    @Test
    fun `nonroot fixings should not change permanent term identities`() {
        withInstalledSystem { lp, system ->
            assertTrue(lp.atLevel(1))
            assertTrue(lp.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2)), axiom))
            assertTrue(lp.assertBound(0, true, ExactLpSide(ExactLpNumber.of(2)), axiom))
            assertTrue(system.assertRow(row(listOf(1, 1), 3), axiom))
            assertEquals(1, assertNotNull(lp.state).model.m)
            assertTrue(lp.atLevel(0))
            assertTrue(system.assertRow(row(listOf(-2, -2), -8), axiom))

            val result = assertNotNull(lp.solve())

            assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
            val point = assertNotNull(result.exactPrimal)
            assertTrue(point[0] + point[1] >= BigFraction.ofLong(4))
            assertEquals(1, assertNotNull(lp.state).model.m)
        }
    }

    @Test
    fun `unavailable root fixing premises should withhold the whole conflict`() {
        withInstalledSystem { lp, system ->
            val session = initializedSession(lp)
            assertTrue(lp.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2))))
            assertTrue(lp.assertBound(0, true, ExactLpSide(ExactLpNumber.of(2))))
            assertTrue(system.assertRow(row(listOf(1, 1), 3), axiom))
            assertTrue(lp.assertBound(1, false, ExactLpSide(ExactLpNumber.of(2)), axiom))

            assertNull(assertIs<ComponentResult.Conflict>(lp.propagate(session)).explanation)
        }
    }

    @Test
    fun `declared fixed columns should retain exact source values and integer identity`() {
        val source = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(2.0), intArrayOf(0), doubleArrayOf(-4.0), LinearOp.EQ, 2.0),
            intBounds = IntBounds.fromModelBounds(longArrayOf(7), longArrayOf(7), null, null),
        )
        withInstalledSystem(source) { lp, system ->
            assertTrue(system.assertRow(row(listOf(-4, 2), 2), axiom))
            assertTrue(system.assertRow(row(listOf(4, -2), -2), axiom))

            val result = assertNotNull(lp.solve())

            assertEquals(listOf(BigFraction.ofLong(3), BigFraction.ofLong(7)), result.exactPrimal?.take(2))
            assertEquals(0, assertNotNull(lp.state).model.m)
            assertTrue(assertNotNull(lp.state).model.column(1).integral)
            assertFalse(assertNotNull(lp.state).model.column(0).integral)
        }
    }

    @Test
    fun `a guarded definition should survive retraction while its strict bound retracts`() {
        val factor = Linear.reified(Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1),
            doubleArrayOf(1.0, 2.0), LinearOp.LE, 0.0, strict = true)
        val source = source().withFactors(arrayOf(factor))
        val form = factor.linearRows.single().exactForm(2)
        withInstalledSystem(source) { lp, system ->
            val session = SearchSession(listOf(lp))
            assertIs<ComponentResult.Consistent>(session.initialize())
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            assertTrue(system.assertComparison(form.comparison(true) { false }, null, premise(0)))
            val first = assertNotNull(assertNotNull(lp.solve()).exactPrimal)
            assertTrue(first[0] + BigFraction.ofLong(2) * first[1] < BigFraction.ZERO)

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.propagate())
            session.push(SearchDecision.Bool(Lit.make(0, false)))
            assertTrue(system.assertComparison(form.comparison(false) { false }, null,
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, false)))))

            val sibling = assertNotNull(assertNotNull(lp.solve()).exactPrimal)
            assertTrue(sibling[0] + BigFraction.ofLong(2) * sibling[1] >= BigFraction.ZERO)
            assertEquals(2, assertNotNull(lp.state).model.n)
            assertEquals(1, assertNotNull(lp.state).model.m)
            assertNull(lp.state?.activeSide(2, true))
        }
    }

    @Test
    fun `a deferred definition should retain the numerical row limit across siblings`() {
        val factor = reifiedRealRow(Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.LE, 3.0)
        val source = source().withFactors(arrayOf(factor))
        val form = factor.linearRows.single().exactForm(2)
        withInstalledSystem(source, maxRows = 0) { lp, system ->
            for (truth in listOf(true, false)) {
                assertTrue(lp.atLevel(1))

                assertFalse(system.assertComparison(form.comparison(truth) { false }, null, axiom))

                assertEquals(2, assertNotNull(lp.state).model.numVars)
                assertEquals(0, assertNotNull(lp.state).model.m)
                assertTrue(lp.atLevel(0))
            }
        }
    }
}
