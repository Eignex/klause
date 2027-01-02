package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.solver.theory.PolynomialTheoryResource
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class QuadraticNativeScopeTest {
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
