package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.formats.smtlib.polynomialSource
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialTheoryServiceTest {
    @Test
    fun `a query should charge its supplied accounting owner`() {
        val source = polynomialSource("(= x 1)", reals = "x")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        var charged = 0L
        val control = ExecutionControl(accounting = WorkMeter { charged += it })

        val result = service.invocation().use { it.check(cancellation = control) }

        assertIs<QfNraResult.Satisfiable>(result)
        assertTrue(charged > 0L)
        assertEquals(result.stats.workSpent, charged)
    }

    @Test
    fun `a resumed query should charge its current containing admission owner`() {
        val source = polynomialSource("(= (* x x) 2)", reals = "x")
        val first = QuadraticNativeScope(PolynomialTheoryParams(), concurrent = false)
        val second = QuadraticNativeScope(PolynomialTheoryParams(), concurrent = false)
        var current = first.polynomial
        val control = object : ExecutionControl() {
            override fun isCancelled(): Boolean = current()
            override val accounting get() = current.accounting
            override val admission get() = admissionFrom(current)
        }
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        service.invocation(QfNraParams(cancellation = control)).use { invocation ->
            val pending = invocation.prepareCheck()
            assertNull(pending.next())
            val prefix = first.work
            current = second.polynomial

            var result: QfNraResult? = null
            while (result == null) result = pending.next()

            assertIs<QfNraResult.Satisfiable>(result)
            assertTrue(prefix > 0L && second.work > 0L)
            assertEquals(prefix, first.work)
            assertEquals(first.work + second.work, result.stats.workSpent)
        }
    }

    @Test
    fun `projection continuation should retain native charges and refutation`() {
        val source = polynomialSource(
            "(= y (* x x))",
            "(= (* x x) 2)",
            "(= (* y y) 3)",
            reals = "x y",
        )
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        val complete = service.invocation().use { assertIs<QfNraResult.Unsatisfiable>(it.check()) }
        assertTrue(complete.stats.projectedPolynomials > 0 || complete.stats.envelopeRefutations > 0)

        service.invocation(QfNraParams(maximumWork = complete.stats.workSpent + 1)).use { invocation ->
            val pending = invocation.prepareCheck()
            var result: QfNraResult? = null
            var pauses = 0
            while (result == null) {
                result = pending.next()
                if (result == null) pauses++
            }

            assertIs<QfNraResult.Unsatisfiable>(result)
            assertTrue(pauses > 0)
            assertEquals(complete.stats, result.stats)
            assertEquals(complete.stats, invocation.stats)
            assertEquals(1L, invocation.queries)
        }
    }

    @Test
    fun `paused query should retain native work without repeating preparation`() {
        val source = polynomialSource("(= (* x x) 2)", reals = "x")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        val required = service.invocation().use { it.check().stats.workSpent }

        service.invocation(QfNraParams(maximumWork = required + 1)).use { invocation ->
            val pending = invocation.prepareCheck()
            assertNull(pending.next())
            val preparedWork = invocation.stats.workSpent
            assertTrue(preparedWork > 0)
            var result: QfNraResult? = null
            while (result == null) result = pending.next()

            assertIs<QfNraResult.Satisfiable>(result)
            assertEquals(required, invocation.stats.workSpent)
            assertEquals(1L, invocation.queries)
            assertEquals(QfNraReason.WorkLimit, assertIs<QfNraResult.Unknown>(invocation.check()).reason)
        }
    }

    @Test
    fun `closing paused query should retain charges and reject continuation`() {
        val source = polynomialSource("(= x 1)", reals = "x")
        val invocation = PolynomialTheoryService(source.formula, source.boolCount, source.realCount).invocation()
        val pending = invocation.prepareCheck()
        assertNull(pending.next())
        val charged = invocation.stats.workSpent

        invocation.close()
        invocation.close()

        assertEquals(charged, invocation.stats.workSpent)
        assertFailsWith<IllegalStateException> { pending.next() }
    }

    @Test
    fun `solve cancellation should terminate paused query without a partial witness`() {
        val source = polynomialSource("(= x 1)", reals = "x")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        var cancelled = false
        service.invocation(QfNraParams(cancellation = ExecutionControl { cancelled })).use { invocation ->
            val pending = invocation.prepareCheck()
            assertNull(pending.next())
            cancelled = true

            val result = pending.next()

            assertEquals(QfNraReason.Interrupted, assertIs<QfNraResult.Unknown>(result).reason)
        }
    }

    @Test
    fun `query bounds should not replace fixed source coordinates`() {
        val source = polynomialSource("true", reals = "x")
        val service = PolynomialTheoryService(source.formula, 0, 1, mapOf(0 to BigFraction.ONE))
        val contradictory = PolynomialCondition(
            lower = mapOf(0 to BigFraction.ofLong(2)),
            upper = mapOf(0 to BigFraction.ofLong(2)),
        )

        service.invocation().use { invocation ->
            assertIs<QfNraResult.Unsatisfiable>(invocation.check(contradictory))
            val witness = assertIs<QfNraResult.Satisfiable>(invocation.check()).assignment
            assertEquals(BigFraction.ONE, witness.realValue(0).rational)
        }
    }

    @Test
    fun `conditioned queries should isolate finite pins`() {
        val source = polynomialSource("(= (* x x) k)", reals = "x k")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)

        service.invocation().use { invocation ->
            val negative = PolynomialCondition(
                lower = mapOf(1 to BigFraction.MINUS_ONE),
                upper = mapOf(1 to BigFraction.MINUS_ONE),
            )
            val positive = PolynomialCondition(
                lower = mapOf(1 to BigFraction.ofLong(2)),
                upper = mapOf(1 to BigFraction.ofLong(2)),
            )
            assertIs<QfNraResult.Unsatisfiable>(invocation.check(negative))
            val witness = assertIs<QfNraResult.Satisfiable>(invocation.check(positive)).assignment
            assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(-2, 0, 1), witness.realValue(0)))
            assertIs<QfNraResult.Unsatisfiable>(invocation.check(negative))
        }
    }

    @Test
    fun `widening a numeric condition discards its nonlinear refutation`() {
        val source = polynomialSource("(= (* x x) 2)", reals = "x")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        val narrow = PolynomialCondition(lower = mapOf(0 to BigFraction.ZERO),
            upper = mapOf(0 to BigFraction.ONE))
        val wide = PolynomialCondition(lower = mapOf(0 to BigFraction.ZERO),
            upper = mapOf(0 to BigFraction.ofLong(2)))

        service.invocation().use { invocation ->
            assertIs<QfNraResult.Unsatisfiable>(invocation.check(narrow))

            val witness = assertIs<QfNraResult.Satisfiable>(invocation.check(wide)).assignment

            assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(-2, 0, 1), witness.realValue(0)))
            assertTrue(AlgebraicArithmetic().sign(witness.realValue(0)) > 0)
        }
    }

    @Test
    fun `retracting a strict premise retains a singular nonlinear completion`() {
        val source = polynomialSource(
            "(and (= (* x y) 0) (=> b (> x 0)) (=> (not b) (= x 0)))", reals = "x y", bools = "b",
        )
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        val fixed = mapOf(1 to BigFraction.ONE)

        service.invocation().use { invocation ->
            for (pin in listOf(true, false, true)) {
                val result = invocation.check(PolynomialCondition(
                    bools = mapOf(0 to pin), lower = fixed, upper = fixed,
                ))

                if (pin) assertIs<QfNraResult.Unsatisfiable>(result) else {
                    val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
                    assertFalse(witness.boolValue(0))
                    assertEquals(BigFraction.ZERO, witness.realValue(0).rational)
                    assertEquals(BigFraction.ONE, witness.realValue(1).rational)
                }
            }
        }
    }

    @Test
    fun `Boolean query conditions should preserve correlation`() {
        val source = polynomialSource("(or b (= (* x x) (- 1)))", reals = "x", bools = "b")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)

        service.invocation().use { invocation ->
            assertIs<QfNraResult.Unsatisfiable>(invocation.check(PolynomialCondition(bools = mapOf(0 to false))))
            val witness = assertIs<QfNraResult.Satisfiable>(
                invocation.check(PolynomialCondition(bools = mapOf(0 to true))),
            ).assignment
            assertEquals(true, witness.boolValue(0))
        }
    }

    @Test
    fun `native work should reach caller meter once`() {
        val source = polynomialSource("(= x 1)", reals = "x")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        var charged = 0L
        val token = ExecutionControl(accounting = WorkMeter { charged += it })

        service.invocation(QfNraParams(cancellation = token)).use { invocation ->
            invocation.check()
            invocation.check()
            assertEquals(invocation.stats.workSpent, charged)
        }
    }

    @Test
    fun `cancelled query should not contaminate a fresh invocation`() {
        val source = polynomialSource("(= x 1)", reals = "x")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)

        service.invocation().use { invocation ->
            assertEquals(
                QfNraReason.Interrupted,
                assertIs<QfNraResult.Unknown>(invocation.check(cancellation = ExecutionControl { true })).reason,
            )
        }
        service.invocation().use { assertIs<QfNraResult.Satisfiable>(it.check()) }
    }

    @Test
    fun `compatible Boolean conditions should reuse a witness within the remaining allowance`() {
        val source = polynomialSource("b", "(= (* x x) 2)", reals = "x", bools = "b")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        val initial = service.invocation().use { it.check().stats.workSpent }

        service.invocation(QfNraParams(maximumWork = initial + 10)).use { invocation ->
            assertIs<QfNraResult.Satisfiable>(invocation.check())
            val repeated = invocation.check(PolynomialCondition(bools = mapOf(0 to true)))

            assertTrue(assertIs<QfNraResult.Satisfiable>(repeated).assignment.boolValue(0))
            assertEquals(0L, repeated.stats.projectedPolynomials)
            assertEquals(initial + repeated.stats.workSpent, invocation.stats.workSpent)
            assertEquals(2L, invocation.queries)
        }
    }

    @Test
    fun `incompatible Boolean conditions should still refute the current branch`() {
        val source = polynomialSource("(or b (= (* x x) (- 1)))", reals = "x", bools = "b")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)

        service.invocation().use { invocation ->
            assertIs<QfNraResult.Satisfiable>(invocation.check())
            val contradictory = invocation.check(PolynomialCondition(bools = mapOf(0 to false)))
            val retracted = invocation.check()

            assertIs<QfNraResult.Unsatisfiable>(contradictory)
            assertTrue(assertIs<QfNraResult.Satisfiable>(retracted).assignment.boolValue(0))
        }
    }

    @Test
    fun `numeric bounds should require a fresh check after a retained witness`() {
        val source = polynomialSource("(>= x 0)", "(= (* x x) 1)", reals = "x")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)

        service.invocation().use { invocation ->
            assertIs<QfNraResult.Satisfiable>(invocation.check())
            val result = invocation.check(PolynomialCondition(lower = mapOf(0 to BigFraction.ofLong(2))))

            assertIs<QfNraResult.Unsatisfiable>(result)
        }
    }

    @Test
    fun `cancelled retained witness check should leave a later query available`() {
        val source = polynomialSource("b", bools = "b")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)

        service.invocation().use { invocation ->
            assertIs<QfNraResult.Satisfiable>(invocation.check())
            val cancelled = invocation.check(cancellation = ExecutionControl { true })
            val resumed = invocation.check()

            assertEquals(QfNraReason.Interrupted, assertIs<QfNraResult.Unknown>(cancelled).reason)
            assertTrue(assertIs<QfNraResult.Satisfiable>(resumed).assignment.boolValue(0))
        }
    }

    @Test
    fun `Boolean preferences should share the invocation meter`() {
        val source = polynomialSource("b", bools = "b")
        val service = PolynomialTheoryService(source.formula, source.boolCount, source.realCount)
        var charges = 0L
        val meter = ExecutionControl(accounting = WorkMeter { charges += it })
        val invocation = service.invocation(QfNraParams(cancellation = meter))
        assertIs<QfNraResult.Satisfiable>(invocation.check())

        val preferred = invocation.preferredBool(0, ExecutionControl.Never)
        invocation.close()

        assertEquals(true, preferred)
        assertEquals(invocation.stats.workSpent, charges)
    }

    @Test
    fun `fixed coordinate pins should collapse high degree expression without resource decline`() {
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val overflowProduct = PolynomialExpression.Product(
            listOf(
                PolynomialExpression.Power(x, Int.MAX_VALUE),
                x,
            ),
        )
        val formula = PolynomialRealFormula.Atom(
            overflowProduct,
            PolynomialRelation.EQ,
            PolynomialExpression.Constant.of(BIG_ZERO),
        )
        val service = PolynomialTheoryService(formula, boolCount = 0, realCount = 1)
        val pinnedZero = PolynomialCondition(
            lower = mapOf(0 to BigFraction.ZERO),
            upper = mapOf(0 to BigFraction.ZERO),
        )

        service.invocation().use { invocation ->
            val sat = assertIs<QfNraResult.Satisfiable>(invocation.check(pinnedZero))
            assertEquals(BigFraction.ZERO, sat.assignment.realValue(0).rational)
        }
    }
}
