package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryResource
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class QuadraticNativeScopeTest {
    @Test
    fun `large coefficient products should observe containing stops before the next batch`() {
        lateinit var scope: QuadraticNativeScope
        scope = QuadraticNativeScope(PolynomialTheoryParams(
            maximumWork = 100,
            cancellation = ExecutionControl { scope.work >= 2L },
        ), concurrent = false)
        val coefficient = BigFraction.ofInteger(parseBigInt("1" + "0".repeat(1300)))
        val polynomial = Polynomial.of(List(8) {
            PolynomialTerm(Monomial.of(mapOf(0 to it)), coefficient)
        })
        val arithmetic = PolynomialArithmetic(scope.polynomial)

        assertFailsWith<PolynomialInterrupted> { arithmetic.multiply(polynomial, polynomial) }

        assertEquals(2L, scope.work)
    }

    @Test
    fun `unused sibling reservations should not manufacture native exhaustion`() {
        val scope = QuadraticNativeScope(PolynomialTheoryParams(maximumWork = 5))
        val first = assertNotNull(scope.worker(0).polynomial.admission)
        val second = assertNotNull(scope.worker(1).numerical.admission)
        val held = assertNotNull(first.reserve(5))

        assertNull(second.reserve(1))
        assertFalse(scope.stopped)
        assertEquals(0L, scope.work)
        held.settle(2)
        val remaining = assertNotNull(second.reserve(5))
        remaining.settle(3)

        assertTrue(scope.stopped)
        assertEquals(5L, scope.work)
        assertEquals(2L, scope.polynomialStats.workSpent)
        assertEquals(3L, scope.numericalWork)
    }

    @Test
    fun `a containing deadline should stop every native worker`() {
        val clock = TestTimeSource()
        val scope = QuadraticNativeScope(PolynomialTheoryParams(
            timeout = ExecutionControl.until(clock.markNow() + 1.seconds),
        ))
        val first = scope.worker(0)
        val second = scope.worker(1)
        assertFalse(first.polynomial())

        clock += 1.seconds

        assertTrue(first.polynomial())
        assertTrue(second.numerical())
        assertTrue(scope.polynomial())
    }

    @Test
    fun `a containing representation decline should stop existing workers`() {
        val scope = QuadraticNativeScope(PolynomialTheoryParams())
        val worker = scope.worker(0)

        scope.decline(PolynomialResource.MATRIX_CELLS)

        assertTrue(worker.polynomial())
        assertTrue(scope.polynomial())
    }

    @Test
    fun `worker native charges should reach the containing meter once`() {
        var forwarded = 0L
        val lifetime = ExecutionControl(accounting = WorkMeter { forwarded += it })
        val scope = QuadraticNativeScope(PolynomialTheoryParams(cancellation = lifetime))
        val complete = scope.worker(0)
        val heuristic = scope.worker(1)

        complete.polynomial.charge(3)
        complete.numerical.charge(2)
        heuristic.polynomial.charge(7)
        complete.observe(QfNraStats(1, 2, 3))
        heuristic.observe(QfNraStats(4, 5, 7))

        assertEquals(12L, forwarded)
        assertEquals(12L, scope.work)
        assertEquals(5L, complete.work)
        assertEquals(7L, heuristic.work)
        assertEquals(PolynomialTheoryStats(5, 7, 10), scope.polynomialStats)
        assertEquals(PolynomialTheoryStats(1, 2, 3), complete.polynomialStats)
    }

    @Test
    fun `containing exhaustion should stop siblings without renewing arithmetic allowance`() {
        val scope = QuadraticNativeScope(PolynomialTheoryParams(maximumWork = 4))
        val complete = scope.worker(0)
        val heuristic = scope.worker(1)

        complete.polynomial.charge(2)
        assertFalse(heuristic.stopped)
        heuristic.numerical.charge(3)

        assertTrue(complete.stopped)
        assertTrue(heuristic.stopped)
        assertTrue(scope.worker(2).stopped)
        assertEquals(5L, scope.work)
    }

    @Test
    fun `retained worker quota should not take unused sibling allowance`() {
        val scope = QuadraticNativeScope(PolynomialTheoryParams(maximumWork = 100))
        val complete = scope.worker(0, maximumWork = 2)
        val heuristic = scope.worker(1, maximumWork = 3)

        complete.polynomial.charge(2)

        assertTrue(complete.stopped)
        assertTrue(scope.worker(0, maximumWork = 2).stopped)
        assertFailsWith<IllegalArgumentException> { scope.worker(0, maximumWork = 3) }
        assertFalse(heuristic.stopped)
        assertFalse(scope.stopped)
        assertEquals(2L, complete.work)
    }

    @Test
    fun `worker representation decline should preserve another worker native lifetime`() {
        val scope = QuadraticNativeScope(PolynomialTheoryParams())
        val heuristic = scope.worker(1)
        val complete = scope.worker(0)

        heuristic.decline(PolynomialResource.MATRIX_CELLS)

        assertTrue(heuristic.stopped)
        assertFalse(complete.stopped)
        assertFalse(scope.stopped)
        assertEquals(PolynomialTheoryResource.MatrixCells, heuristic.resource)
    }

    @Test
    fun `work scheduled tokens preserve scheduling flag and hide emergency deadline`() {
        val clock = TestTimeSource()
        val scope = QuadraticNativeScope(PolynomialTheoryParams(
            timeout = ExecutionControl.until(clock.markNow() + 1.seconds),
            cancellation = ExecutionControl.workScheduled(),
        ), concurrent = false)
        val worker = scope.worker(0)

        assertTrue(scope.numerical.workScheduled)
        assertTrue(scope.polynomial.workScheduled)
        assertTrue(worker.numerical.workScheduled)
        assertTrue(worker.polynomial.workScheduled)
        assertNull(scope.numerical.deadline())
        assertNull(scope.polynomial.deadline())
        assertFalse(scope.numerical())

        clock += 1.seconds

        assertTrue(scope.numerical())
        assertTrue(scope.polynomial())
        assertTrue(worker.numerical())
    }
}
