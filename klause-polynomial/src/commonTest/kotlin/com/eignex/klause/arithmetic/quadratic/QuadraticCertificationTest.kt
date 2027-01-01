package com.eignex.klause.arithmetic.quadratic

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class QuadraticCertificationTest {
    private val checker = QuadraticCertification()

    @Test
    fun `cross coefficients should retain their literal product value`() {
        val model = QuadraticModel(listOf(q(0), q(0)), listOf(listOf(q(2), q(3)), listOf(q(3), q(4))))

        val value = checker.evaluate(model, listOf(q(2), q(5)))

        assertEquals(q(84), value)
    }

    @Test
    fun `stationarity and convexity should certify an attained rational optimum`() {
        val model = QuadraticModel(listOf(q(-1)), listOf(listOf(q(2))))

        val bound = checker.bound(model, QuadraticStationaryCertificate(listOf(q(1) * q(2).reciprocal()), emptyList()))

        assertEquals(q(-1) * q(4).reciprocal(), assertNotNull(bound).value)
        assertNotNull(checker.optimum(bound))
    }

    @Test
    fun `dual bound should not require a feasible stationary anchor`() {
        val model = QuadraticModel(
            listOf(q(0)),
            listOf(listOf(q(2))),
            rows = listOf(QuadraticRow(listOf(q(-1)), q(-2), QuadraticRowRelation.LE)),
        )

        val bound = checker.bound(model, QuadraticStationaryCertificate(listOf(q(1)), listOf(q(2))))

        assertEquals(q(3), assertNotNull(bound).value)
        assertNull(checker.optimum(bound))
    }

    @Test
    fun `wrong dual multiplier should not certify a stationary point`() {
        val model = QuadraticModel(listOf(q(-1)), listOf(listOf(q(2))))

        val bound = checker.bound(model, QuadraticStationaryCertificate(listOf(q(1)), emptyList()))

        assertNull(bound)
    }

    @Test
    fun `negative inequality multipliers should not certify a lower bound`() {
        val model = QuadraticModel(
            listOf(q(1)),
            listOf(listOf(q(0))),
            rows = listOf(QuadraticRow(listOf(q(1)), q(0), QuadraticRowRelation.LE)),
        )

        assertNull(checker.bound(model, QuadraticStationaryCertificate(listOf(q(0)), listOf(q(-1)))))
    }

    @Test
    fun `nonconvex stationary point should not certify a global bound`() {
        val model = QuadraticModel(listOf(q(0)), listOf(listOf(q(-2))))

        assertNull(checker.bound(model, QuadraticStationaryCertificate(listOf(q(0)), emptyList())))
    }

    @Test
    fun `zero diagonal with a nonzero cross term should not be positive semidefinite`() {
        val model = QuadraticModel(listOf(q(0), q(0)), listOf(listOf(q(0), q(1)), listOf(q(1), q(0))))

        assertEquals(false, checker.positiveSemidefinite(model))
    }

    @Test
    fun `rank deficient convex objective should retain a global certificate`() {
        val model = QuadraticModel(listOf(q(0), q(0)), listOf(listOf(q(2), q(2)), listOf(q(2), q(2))))

        assertNotNull(checker.bound(model, QuadraticStationaryCertificate(listOf(q(1), q(-1)), emptyList())))
    }

    @Test
    fun `a strict boundary should exclude the stationary anchor from attained optima`() {
        val model = QuadraticModel(
            listOf(q(0)),
            listOf(listOf(q(2))),
            rows = listOf(QuadraticRow(listOf(q(-1)), q(0), QuadraticRowRelation.LT)),
        )
        val bound = assertNotNull(checker.bound(model, QuadraticStationaryCertificate(listOf(q(0)), listOf(q(0)))))

        assertNull(checker.optimum(bound))
    }

    @Test
    fun `feasible improving recession ray should certify unboundedness`() {
        val model = QuadraticModel(
            listOf(q(-1)),
            listOf(listOf(q(0))),
            rows = listOf(QuadraticRow(listOf(q(-1)), q(0), QuadraticRowRelation.LT)),
        )

        assertTrue(checker.isImprovingRay(model, listOf(q(1)), listOf(q(1))))
    }

    @Test
    fun `negative curvature recession ray should certify nonconvex unboundedness`() {
        val model = QuadraticModel(listOf(q(0)), listOf(listOf(q(-2))))

        assertTrue(checker.isImprovingRay(model, listOf(q(0)), listOf(q(1))))
    }

    @Test
    fun `improving direction blocked by a source row should not certify unboundedness`() {
        val model = QuadraticModel(
            listOf(q(-1)),
            listOf(listOf(q(0))),
            rows = listOf(QuadraticRow(listOf(q(1)), q(2), QuadraticRowRelation.LE)),
        )

        assertFalse(checker.isImprovingRay(model, listOf(q(0)), listOf(q(1))))
    }

    @Test
    fun `positive curvature should not certify unlimited improvement`() {
        val model = QuadraticModel(listOf(q(-1)), listOf(listOf(q(2))))

        assertFalse(checker.isImprovingRay(model, listOf(q(0)), listOf(q(1))))
    }

    @Test
    fun `matrix allocation cap should decline instead of truncating the objective`() {
        val model = QuadraticModel(listOf(q(0)), listOf(listOf(q(2))))
        val limited = QuadraticCertification(QuadraticControl(maximumMatrixCells = 0))

        val stop = assertFailsWith<QuadraticInterrupted> { limited.positiveSemidefinite(model) }

        assertEquals(QuadraticStop.MATRIX_LIMIT, stop.reason)
    }

    private fun q(value: Long): BigFraction = BigFraction.ofLong(value)
}
