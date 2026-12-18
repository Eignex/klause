package com.eignex.klause.lp.engine

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.relaxation.LpExplanation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FloatEvidenceTest {
    @Test
    fun `a float deduction bound should not exceed the LP optimum and should stay within tolerance of it`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 9L, cost = 1L)
            val y = addVar(0L, 9L, cost = 1L)
            addRow(intArrayOf(x, y), longArrayOf(2L, 2L), Relation.GE, 3L)
        }.build(Sense.MINIMIZE)
        val result = assertNotNull(RevisedSimplex(model).solve())

        val bound = assertNotNull(FloatDeductionCertificate.of(model, result.duals)).lowerBound

        assertTrue(bound <= 1.5 && bound > 1.5 - 1e-5, "bound $bound")
    }

    @Test
    fun `a float deduction certificate should decline a reduced cost that needs an open side`() {
        val model = LpBuilder().apply {
            val x = addFreeVar(0L, null, cost = -1L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        }.build(Sense.MINIMIZE)

        assertNull(FloatDeductionCertificate.of(model, doubleArrayOf(0.0)))
    }

    @Test
    fun `float reduced-cost fixing should allow exactly the movement the objective gap pays for`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 9L, cost = 1L)
            val y = addVar(0L, 9L, cost = 2L)
            addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.GE, 1L)
        }.build(Sense.MINIMIZE)
        val result = assertNotNull(RevisedSimplex(model).solve())
        val certificate = assertNotNull(FloatDeductionCertificate.of(model, result.duals))

        assertEquals(1, certificate.reducedCostSign(1))
        assertEquals(2L, certificate.fixSteps(1, 3L, 0L))
    }

    @Test
    fun `a float farkas ray should prove an infeasible system`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 9L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 3L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.LE, 2L)
        }.build(Sense.MINIMIZE)
        val simplex = RevisedSimplex(model)
        assertNull(simplex.solve())

        assertNotNull(floatFarkasRay(model, assertNotNull(simplex.infeasibleRay)))
    }

    @Test
    fun `a stopped numerical proof supplies no refutation`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 5L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 6L)
        }.build(Sense.MINIMIZE)
        val simplex = RevisedSimplex(model)
        assertNull(simplex.solve())
        var stopped = false

        val ray = floatFarkasRay(
            model, assertNotNull(simplex.infeasibleRay), cancellation = ExecutionControl { stopped },
        ) { work -> if (work > model.m) stopped = true }

        assertNull(ray)
    }

    @Test
    fun `a float farkas ray should not refute a feasible system`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 9L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 2L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.LE, 3L)
        }.build(Sense.MINIMIZE)

        assertNull(floatFarkasRay(model, doubleArrayOf(1.0, 1.0)))
        assertNull(floatFarkasRay(model, doubleArrayOf(1.0, -1.0)))
    }

    @Test
    fun `a float deduction bound at an integral optimum should not round up past it`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 9L, cost = 1L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 3L)
        }.build(Sense.MINIMIZE)
        val result = assertNotNull(RevisedSimplex(model).solve())

        val certificate = assertNotNull(FloatDeductionCertificate.of(model, result.duals))

        assertTrue(certificate.lowerBound < 3.0 && certificate.lowerBound > 3.0 - 1e-5)
        assertEquals(3L, certificate.objectiveBoundCeil(0L))
    }

    @Test
    fun `a float farkas ray should not drop an open column it meets`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 1L)
            val z = addOpenAboveVar(0L)
            addRow(intArrayOf(x, z), longArrayOf(1L, 1L), Relation.GE, 1_000_000_000L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        }.build(Sense.MINIMIZE)

        assertNull(floatFarkasRay(model, doubleArrayOf(1e-7, 1.0)))
    }

    @Test
    fun `a farkas ray meeting an open column should fold in the row that bounds it and stay citable`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 1L)
            val z = addOpenAboveVar(0L)
            addRow(intArrayOf(z, x), longArrayOf(1L, -1L), Relation.GE, 1L)
            addRow(intArrayOf(z), longArrayOf(1L), Relation.LE, 0L)
        }.build(Sense.MINIMIZE)
        val base = listOf(doubleArrayOf(1.0, 1.0), doubleArrayOf(1.0, -1.0)).first { floatFarkasRay(model, it) != null }

        val relaxation = LpRelaxation(model, intArrayOf(0, 1), BooleanArray(2), 0L, intArrayOf(0, 1), intArrayOf())
        val session = PropagationSession(Problem(0, 2, arrayOf(IntDomain(0, 1), IntDomain(0, 100)), arrayOf<Factor>()))

        val rays = listOf(1.0 + 1e-3, 1.0 - 1e-3).map { floatFarkasRay(model, doubleArrayOf(base[0], base[1] * it)) }

        assertTrue(rays.all { LpExplanation.infeasibilityClause(relaxation, assertNotNull(it), session) != null })
    }

    @Test
    fun `an integral farkas ray should be checked at the finite side its exact combination meets`() {
        val source = assertNotNull(
            LpBuilder().apply {
                val x = addOpenAboveVar(-1_000_000L)
                addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, -2_000_000L)
            }.build(Sense.MINIMIZE).authoritativeModel(),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        val refuted = listOf(1L, -1L).filter { refutesInBox(model, FloatEvidenceModel(model), longArrayOf(it)) }

        assertTrue(refuted.isEmpty())
    }

    @Test
    fun `integer ray combinations should retain wide and fractional coefficients exactly`() {
        val large = Long.MAX_VALUE
        val half = BigFraction.of(bigIntOf(1L), bigIntOf(2L))
        val zero = ExactLpNumber.of(0L)
        val source = ExactLpModel(
            listOf(List(3) { ExactLpEntry(it, ExactLpNumber.of(large)) } +
                ExactLpEntry(3, ExactLpNumber.of(half))),
            List(4) { zero }, List(5) { ExactLpColumn(ExactLpBounds()) }, List(4) { ExactLpRow() },
            ExactLpObjective(listOf(zero) + List(4) { zero }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val accumulator = Int128()
        val product = BigFraction.ofLong(large) * BigFraction.ofLong(large)

        for ((ray, expected) in listOf(
            longArrayOf(large, 0L, 0L, 0L) to product,
            longArrayOf(large, large, large, 0L) to product * BigFraction.ofLong(3L),
            longArrayOf(0L, 0L, 0L, -1L) to BigFraction.ZERO - half,
        )) {
            assertEquals(expected, model.integerRayColumnCombination(0, ray, accumulator))
        }
    }

    @Test
    fun `a rounded float farkas ray should never rest on an open side`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 1L)
            val z = addOpenAboveVar(0L)
            addRow(intArrayOf(z, x), longArrayOf(1L, -1L), Relation.GE, 1L)
            addRow(intArrayOf(z), longArrayOf(1L), Relation.LE, 0L)
        }.build(Sense.MINIMIZE)
        val base = listOf(doubleArrayOf(1.0, 1.0), doubleArrayOf(1.0, -1.0)).first { floatFarkasRay(model, it) != null }

        val rays = listOf(1.0 + 1e-9, 1.0 - 1e-9).map { floatFarkasRay(model, doubleArrayOf(base[0], base[1] * it)) }

        for (ray in rays.filterNotNull().filter { it.isNotEmpty() }) {
            var open = 0L
            model.forEachInColumn(1) { row, a -> open += ray[row] * a }
            assertTrue(open <= 0L)
        }
    }

    @Test
    fun `a tiny reduced cost on an open side should not raise the bound past the optimum`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 1L)
            val z = addOpenAboveVar(0L)
            val u = addVar(0L, 100_000_000L)
            addRow(intArrayOf(z, u), longArrayOf(1L, -1L), Relation.EQ, 100_000_000L)
        }.build(Sense.MINIMIZE)

        val bound = FloatDeductionCertificate.of(model, doubleArrayOf(5e-8))?.lowerBound

        assertTrue(bound == null || bound <= 0.0, "bound $bound")
    }

    @Test
    fun `a reduced cost beyond tolerance on an open side should be priced at the bound its row implies`() {
        val certificate = assertNotNull(FloatDeductionCertificate.of(openColumnModel(), doubleArrayOf(0.5)))

        assertEquals(-5e7, certificate.lowerBound, 1.0)
    }

    @Test
    fun `a row-implied open side should cite its row and only the bound sides that row reads`() {
        val certificate = assertNotNull(FloatDeductionCertificate.of(openColumnModel(), doubleArrayOf(0.5)))

        assertTrue(certificate.dualNonzeroRow(0))
        assertEquals(UPPER_SIDE, certificate.extraCitedSides(2) and BOTH_SIDES)
    }

    @Test
    fun `both floating child checks reuse the parent row intervals`() {
        val state = LpExactState(assertNotNull(openColumnModel().authoritativeModel()))
        val model = assertNotNull(state.ownerWorkingModel())
        val meter = LpProjectionMeter(10_000L)
        val checker = FloatDeductionCertificate.ChildBounds(model, meter)
        val dual = doubleArrayOf(0.5)

        assertNotNull(checker.lowerBound(dual, FloatChildSide(2, true, 50_000_000.0)))
        val firstWork = meter.work
        assertNotNull(checker.lowerBound(dual, FloatChildSide(2, false, 50_000_001.0)))

        assertTrue(meter.work - firstWork < firstWork)
    }

    @Test
    fun `a reduced cost within rounding on a side no row bounds should count as zero`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 1L)
            val z = addRealVar(0.0, null, cost = 0.001)
            val w = addRealVar(0.0, null, cost = 0.001)
            addRow(intArrayOf(z, w), longArrayOf(1L, -1L), Relation.EQ, 0L)
        }.build(Sense.MINIMIZE)

        assertNotNull(FloatDeductionCertificate.of(model, doubleArrayOf(0.001)))
    }

    @Test
    fun `a float deduction certificate should derive direct objective integrality and round up`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 9L, cost = 1L)
            val y = addVar(0L, 9L, cost = 1L)
            addRow(intArrayOf(x, y), longArrayOf(2L, 2L), Relation.GE, 3L)
        }.build(Sense.MINIMIZE)
        val result = assertNotNull(RevisedSimplex(model).solve())

        val certificate = assertNotNull(FloatDeductionCertificate.of(model, result.duals))

        assertTrue(certificate.isIntegralObjective())
        assertEquals(emptyList(), certificate.integralObjectiveRows()?.toList())
        assertEquals(2.0, certificate.roundedLowerBound)
    }

    @Test
    fun `a float deduction certificate should not round a non-integral objective`() {
        for (cost in listOf(0.5, 1.000001)) {
            val model = LpBuilder().apply {
                val x = addVar(0L, 9L, cost = 0L)
                val r = addRealVar(0.0, 9.0, cost = cost)
                addRealRow(intArrayOf(x, r), doubleArrayOf(-1.0, 1.0), Relation.EQ, 0.0)
                addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 3L)
            }.build(Sense.MINIMIZE)
            val result = assertNotNull(RevisedSimplex(model).solve())

            val certificate = assertNotNull(FloatDeductionCertificate.of(model, result.duals))

            assertFalse(certificate.isIntegralObjective())
            assertNull(certificate.integralObjectiveRows())
            assertEquals(certificate.lowerBound, certificate.roundedLowerBound)
        }
    }

    @Test
    fun `a float deduction certificate should derive objective integrality through a global equality row`() {
        for (external in listOf(5.0, 5.25)) {
            val source = assertNotNull(
                LpBuilder().apply {
                    val x = addVar(3L, 10L)
                    val r = addRealVar(3.0, 10.0, cost = 2.0)
                    addRealRow(intArrayOf(x, r), doubleArrayOf(-1.0, 1.0), Relation.EQ, 0.0)
                }.build(Sense.MINIMIZE).authoritativeModel(),
            )
            val objective = ExactLpObjective(
                List(source.numVars) { source.objective.cost(it) },
                source.objective.constant,
                scale = ExactLpNumber.of(2L),
                externalConstant = ExactLpNumber.of(assertNotNull(BigFraction.ofDouble(external))),
            )
            val model = assertNotNull(LpExactState(source.withObjective(objective)).toWorkingModel())

            val certificate = assertNotNull(FloatDeductionCertificate.of(model, doubleArrayOf(0.0)))

            assertEquals(if (external == 5.0) listOf(0) else null, certificate.integralObjectiveRows()?.toList())
        }
    }

    @Test
    fun `a float deduction certificate should reject inequality and scoped-slack objective definitions`() {
        val inequality = LpBuilder().apply {
            val x = addVar(0L, 10L)
            val r = addRealVar(0.0, 10.0, cost = 1.0)
            addRealRow(intArrayOf(x, r), doubleArrayOf(-1.0, 1.0), Relation.GE, 0.0)
        }.build(Sense.MINIMIZE)
        assertNull(assertNotNull(FloatDeductionCertificate.of(inequality, doubleArrayOf(0.0))).integralObjectiveRows())

        val source = assertNotNull(
            LpBuilder().apply {
                val x = addVar(0L, 10L)
                val r = addRealVar(0.0, 10.0, cost = 1.0)
                addRealRow(intArrayOf(x, r), doubleArrayOf(-1.0, 1.0), Relation.EQ, 0.0)
            }.build(Sense.MINIMIZE).authoritativeModel(),
        )
        val slack = source.column(source.n)
        val premises = ExactLpPremises(emptyList(), listOf(0))
        val bounds = ExactLpBounds(
            slack.bounds.lower?.copy(premises = premises),
            slack.bounds.upper?.copy(premises = premises),
        )
        val scoped = assertNotNull(
            LpExactState(
                source.withBoundColumns(
                    List(source.numVars) { if (it == source.n) slack.copy(bounds = bounds) else source.column(it) },
                ),
            ).toWorkingModel(),
        )
        assertNull(assertNotNull(FloatDeductionCertificate.of(scoped, doubleArrayOf(0.0))).integralObjectiveRows())
    }

    // min x over z - u = 1e8 with z open above and u in [0, 1e8]: the row bounds z by 2e8 through u's upper side.
    private fun openColumnModel() = LpBuilder().apply {
        addVar(0L, 10L, cost = 1L)
        val z = addOpenAboveVar(0L)
        val u = addVar(0L, 100_000_000L)
        addRow(intArrayOf(z, u), longArrayOf(1L, -1L), Relation.EQ, 100_000_000L)
    }.build(Sense.MINIMIZE)
}

private const val UPPER_SIDE = 2
private const val BOTH_SIDES = 3
