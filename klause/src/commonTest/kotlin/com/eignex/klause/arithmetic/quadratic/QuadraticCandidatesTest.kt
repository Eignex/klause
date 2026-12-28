package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class QuadraticCandidatesTest : RuntimeInitializedTest() {
    @Test
    fun `rational reconstruction should certify a coupled convex stationary point`() {
        val model = QuadraticModel(
            listOf(q(-4), q(-6)),
            listOf(listOf(q(2), q(1)), listOf(q(1), q(2))),
        )
        val checker = QuadraticCertification()

        val candidate = assertNotNull(QuadraticCandidates().stationary(model, emptyList()))
        val bound = assertNotNull(checker.bound(model, candidate))

        assertNotNull(checker.optimum(bound))
        assertEquals(listOf(q(2) * q(3).reciprocal(), q(8) * q(3).reciprocal()), candidate.anchor)
    }

    @Test
    fun `equality rows should remain active without a numerical selection`() {
        val model = QuadraticModel(
            listOf(q(0)),
            listOf(listOf(q(2))),
            rows = listOf(QuadraticRow(listOf(q(1)), q(3), QuadraticRowRelation.EQ)),
        )

        val candidate = assertNotNull(QuadraticCandidates().stationary(model, emptyList()))

        assertEquals(listOf(q(3)), candidate.anchor)
        assertEquals(listOf(q(-6)), candidate.multipliers)
    }

    @Test
    fun `inconsistent active equations should produce no candidate`() {
        val model = QuadraticModel(
            listOf(q(0)),
            listOf(listOf(q(2))),
            rows = listOf(
                QuadraticRow(listOf(q(1)), q(2), QuadraticRowRelation.EQ),
                QuadraticRow(listOf(q(1)), q(3), QuadraticRowRelation.EQ),
            ),
        )

        assertNull(QuadraticCandidates().stationary(model, emptyList()))
    }

    @Test
    fun `coupled numerical rows should reconstruct a certified constrained optimum`() {
        val model = QuadraticModel(
            listOf(q(-4), q(-6)),
            listOf(listOf(q(2), q(1)), listOf(q(1), q(2))),
            rows = listOf(
                QuadraticRow(listOf(q(-1), q(0)), q(-2), QuadraticRowRelation.LE),
                QuadraticRow(listOf(q(0), q(-1)), q(10), QuadraticRowRelation.LE),
                QuadraticRow(listOf(q(1), q(1)), q(5), QuadraticRowRelation.EQ),
            ),
        )
        val candidates = QuadraticCandidates()
        val checker = QuadraticCertification()

        val active = assertNotNull(candidates.proposeActiveRows(model, listOf(0.0, 5.0)))
        val candidate = assertNotNull(candidates.stationary(model, active))
        val optimum = assertNotNull(checker.optimum(assertNotNull(checker.bound(model, candidate))))

        assertEquals(listOf(q(2), q(3)), optimum.point)
    }

    @Test
    fun `empty numerical model should select active constant rows`() {
        val model = QuadraticModel(
            emptyList(), emptyList(),
            rows = listOf(
                QuadraticRow(emptyList(), q(0), QuadraticRowRelation.EQ),
                QuadraticRow(emptyList(), q(1), QuadraticRowRelation.LE),
                QuadraticRow(emptyList(), q(0), QuadraticRowRelation.LE),
            ),
        )

        val active = QuadraticCandidates().proposeActiveRows(model, emptyList(), iterations = 1)

        assertEquals(listOf(0, 2), active)
    }

    @Test
    fun `numerical rows should include a changed final coordinate in a large model`() {
        val dimension = 257
        val zero = q(0)
        val one = q(1)
        val two = q(2)
        val coefficients = List(dimension) { if (it == dimension - 1) one else zero }
        val model = QuadraticModel(
            List(dimension) { zero },
            List(dimension) { row -> List(dimension) { column -> if (row == column) two else zero } },
            rows = listOf(
                QuadraticRow(coefficients.map { it.negated() }, q(-2), QuadraticRowRelation.LE),
                QuadraticRow(coefficients, q(1) * q(2).reciprocal(), QuadraticRowRelation.LE),
            ),
        )

        val active = QuadraticCandidates().proposeActiveRows(model, List(dimension) { 0.0 }, iterations = 1)

        assertEquals(listOf(0, 1), active)
    }

    @Test
    fun `numerical proposal should charge its containing work meter`() {
        val model = QuadraticModel(
            listOf(q(0)), listOf(listOf(q(2))),
            rows = listOf(QuadraticRow(listOf(q(-1)), q(-2), QuadraticRowRelation.LE)),
        )
        var charged = 0L
        val token = ExecutionControl(accounting = WorkMeter { charged += it })
        val candidates = QuadraticCandidates(QuadraticControl(token))

        assertNotNull(candidates.proposeActiveRows(model, listOf(0.0), iterations = 1))

        assertTrue(charged > 0L)
    }

    @Test
    fun `exhausting work before a numerical kernel should withhold the proposal`() {
        val model = QuadraticModel(listOf(q(0), q(0)), listOf(listOf(q(2), q(0)), listOf(q(0), q(2))))
        val grant = 2L
        val control = QuadraticControl(maximumWork = grant)

        val stop = assertFailsWith<QuadraticInterrupted> {
            QuadraticCandidates(control).proposeActiveRows(model, listOf(1.0, 1.0), iterations = 1)
        }

        assertEquals(QuadraticStop.WORK_LIMIT, stop.reason)
        assertTrue(control.work <= grant)
    }

    @Test
    fun `cancelling before a numerical kernel should withhold the proposal`() {
        val model = QuadraticModel(listOf(q(0), q(0)), listOf(listOf(q(2), q(0)), listOf(q(0), q(2))))
        val grant = 2L
        val scope = QuadraticNativeScope(PolynomialTheoryParams(maximumWork = grant), concurrent = false)

        val stop = assertFailsWith<QuadraticInterrupted> {
            QuadraticCandidates(QuadraticControl(scope.numerical)).proposeActiveRows(model, listOf(1.0, 1.0),
                iterations = 1)
        }

        assertEquals(QuadraticStop.CANCELLED, stop.reason)
        assertTrue(scope.work <= grant)
    }

    @Test
    fun `nonfinite starting coordinates should decline a numerical proposal`() {
        val model = QuadraticModel(listOf(q(0)), listOf(listOf(q(2))))

        for (value in listOf(Double.NaN, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY)) {
            assertNull(QuadraticCandidates().proposeActiveRows(model, listOf(value)))
        }
    }

    @Test
    fun `nonfinite gradients should decline a numerical proposal`() {
        val model = QuadraticModel(listOf(q(0)), listOf(listOf(q(2))))

        assertNull(QuadraticCandidates().proposeActiveRows(model, listOf(Double.MAX_VALUE), iterations = 1))
    }

    @Test
    fun `nonfinite constraint magnitudes should decline a numerical proposal`() {
        val coefficient = (1..9).fold(q(1)) { value, _ -> value * q(Long.MAX_VALUE) }
        val model = QuadraticModel(
            listOf(q(0)), listOf(listOf(q(2))),
            rows = listOf(QuadraticRow(listOf(coefficient), q(0), QuadraticRowRelation.EQ)),
        )

        val active = QuadraticCandidates().proposeActiveRows(model, listOf(0.0), iterations = 0)

        assertNull(active)
    }

    @Test
    fun `nonfinite final row images should decline a numerical proposal`() {
        val model = QuadraticModel(
            listOf(q(0)), listOf(listOf(q(2))),
            rows = listOf(QuadraticRow(listOf(q(2)), q(0), QuadraticRowRelation.LE)),
        )

        assertNull(QuadraticCandidates().proposeActiveRows(model, listOf(Double.MAX_VALUE), iterations = 0))
    }

    private fun q(value: Long): BigFraction = BigFraction.ofLong(value)
}
