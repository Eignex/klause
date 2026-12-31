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
    fun `a float deduction certificate should decline a reduced cost that needs an open side`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 1L) { addFreeVar(0L, null, cost = -1L) }

        assertNull(FloatDeductionCertificate.of(model, doubleArrayOf(0.0)))
    }

    @Test
    fun `float reduced-cost fixing should allow exactly the movement the objective gap pays for`() {
        val model = singleRowLp(longArrayOf(1L, 1L), Relation.GE, 1L) {
            addVar(0L, 9L, cost = 1L)
            addVar(0L, 9L, cost = 2L)
        }
        val result = assertNotNull(RevisedSimplex(model).solve())
        val certificate = assertNotNull(FloatDeductionCertificate.of(model, result.duals))

        assertEquals(1, certificate.reducedCostSign(1))
        assertEquals(2L, certificate.fixSteps(1, 3L, 0L))
    }

    @Test
    fun `a stopped numerical proof supplies no refutation`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 6L) { addVar(0L, 5L) }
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

    // `x = y` stated twice with opposite signs and coefficients of 1e16, and `small x = small`: x = y = 1 is feasible.
    // The ray (1, 1, 1) sums column x to 1e16 + small - 1e16.
    private fun cancellingModel(small: Long, xUpper: Long): LpModel {
        val large = 10_000_000_000_000_000L
        return LpBuilder().apply {
            val x = addVar(0L, xUpper)
            val y = addVar(0L, 2L)
            addRow(intArrayOf(x, y), longArrayOf(large, -large), Relation.EQ, 0L)
            addRow(intArrayOf(x), longArrayOf(small), Relation.EQ, small)
            addRow(intArrayOf(x, y), longArrayOf(-large, large), Relation.EQ, 0L)
        }.build(Sense.MINIMIZE)
    }

    @Test
    fun `a float ray should not refute through a term lost between two large ones`() {
        assertFalse(floatRayRefutes(cancellingModel(small = 1L, xUpper = 2L), doubleArrayOf(1.0, 1.0, 1.0)))
    }

    @Test
    fun `a farkas ray should not refute uncited through a term lost between two large ones`() {
        assertNull(floatFarkasRay(cancellingModel(small = 1L, xUpper = 2L), doubleArrayOf(1.0, 1.0, 1.0)))
    }

    @Test
    fun `a farkas ray should not be citable through a term rounded between two large ones`() {
        // The column sum rounds from 33 to 32.
        assertNull(floatFarkasRay(cancellingModel(small = 33L, xUpper = 1L), doubleArrayOf(1.0, 1.0, 1.0)))
    }

    @Test
    fun `a float ray should not refute through products that underflow`() {
        // The three rows agree on x, but half of the smallest double rounds to zero.
        val tiny = ExactLpNumber.of(checkNotNull(BigFraction.ofDouble(Double.MIN_VALUE)))
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val equality = exactColumn(0L, 0L)
        val source = ExactLpModel(
            listOf(List(3) { ExactLpEntry(it, one) }),
            List(3) { tiny },
            listOf(exactColumn(0L, 1L)) + List(3) { equality },
            List(3) { ExactLpRow() },
            ExactLpObjective(List(4) { zero }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        assertFalse(floatRayRefutes(model, doubleArrayOf(0.5, 0.5, -1.0)))
    }

    @Test
    fun `a float ray should not refute through an implied bound whose row underflows`() {
        // a x + a y = 2^-1074 and 2^52 x = 1.5 hold at x = 3 * 2^-53 with y = -2^-53 and a = 2^-1022.
        fun number(value: Double) = ExactLpNumber.of(checkNotNull(BigFraction.ofDouble(value)))
        fun fixed(value: Double) = number(value).let { exactColumn(it, it) }
        val unit = 1.0 / (1L shl 53)
        val smallestNormal = 2.2250738585072014e-308
        val source = ExactLpModel(
            listOf(
                listOf(ExactLpEntry(0, number(smallestNormal)), ExactLpEntry(1, number((1L shl 52).toDouble()))),
                listOf(ExactLpEntry(0, number(smallestNormal))),
            ),
            listOf(number(Double.MIN_VALUE), number(1.5)),
            listOf(exactColumn(number(0.0)), fixed(-unit), fixed(0.0), fixed(0.0)),
            List(2) { ExactLpRow() },
            ExactLpObjective(List(4) { number(0.0) }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        assertFalse(floatRayRefutes(model, doubleArrayOf(0.0, 1.0)))
    }

    @Test
    fun `a float ray should refute open columns that cancel up to the rounding of its multipliers`() {
        // x - y = 0 and y - x >= 1, the first scaled by 1e7.
        val model = LpBuilder().apply {
            val x = addFreeVar(0L, null)
            val y = addFreeVar(0L, null)
            addRow(intArrayOf(x, y), longArrayOf(10_000_000L, -10_000_000L), Relation.EQ, 0L)
            addRow(intArrayOf(x, y), longArrayOf(-1L, 1L), Relation.GE, 1L)
        }.build(Sense.MINIMIZE)

        assertTrue(listOf(1.0, -1.0).any { floatRayRefutes(model, doubleArrayOf(1e-7, it)) })
    }

    @Test
    fun `a float ray should refute an open column that cancels exactly`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 1L)
            val z = addFreeVar(0L, null)
            addRow(intArrayOf(z, x), longArrayOf(3L, 1L), Relation.EQ, 9L)
            addRow(intArrayOf(z), longArrayOf(3L), Relation.EQ, 6L)
        }.build(Sense.MINIMIZE)

        assertTrue(floatRayRefutes(model, doubleArrayOf(1.0, -1.0)))
    }

    @Test
    fun `a float deduction bound at an integral optimum should not round up past it`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 3L) { addVar(0L, 9L, cost = 1L) }
        val result = assertNotNull(RevisedSimplex(model).solve())

        val certificate = assertNotNull(FloatDeductionCertificate.of(model, result.duals))

        assertTrue(certificate.lowerBound < 3.0 && certificate.lowerBound > 3.0 - 1e-5)
        assertEquals(3L, certificate.objectiveBoundCeil(0L))
    }

    @Test
    fun `a float farkas ray should not drop an open column it meets`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 1L)
            val z = addFreeVar(0L, null)
            addRow(intArrayOf(x, z), longArrayOf(1L, 1L), Relation.GE, 1_000_000_000L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        }.build(Sense.MINIMIZE)

        assertNull(floatFarkasRay(model, doubleArrayOf(1e-7, 1.0)))
    }

    @Test
    fun `a farkas ray should stay citable when rounding leaves a residue on a column open above`() {
        // a z >= 2 and b z <= 2 with a < b. Neither multiplier ratio is a binary fraction.
        for ((a, b) in listOf(3L to 7L, 4L to 7L, 5L to 7L, 3L to 11L, 5L to 11L)) {
            val model = LpBuilder().apply {
                val z = addFreeVar(0L, null)
                addRow(intArrayOf(z), longArrayOf(a), Relation.GE, 2L)
                addRow(intArrayOf(z), longArrayOf(b), Relation.LE, 2L)
            }.build(Sense.MINIMIZE)
            val rays = listOf(1.0, -1.0).map { doubleArrayOf(1.0, it * a / b) }

            assertTrue(rays.any { floatFarkasRay(model, it)?.isNotEmpty() == true }, "$a/$b")
        }
    }

    @Test
    fun `a farkas ray should stay citable beside a multiplier that is noise on an open row`() {
        // The last row cannot bound z from above, so a multiplier of the wrong sign there has no side to rest on.
        val model = LpBuilder().apply {
            val z = addFreeVar(0L, null)
            addRow(intArrayOf(z), longArrayOf(1L), Relation.GE, 3L)
            addRow(intArrayOf(z), longArrayOf(1L), Relation.LE, 1L)
            addRow(intArrayOf(z), longArrayOf(1L), Relation.GE, 0L)
        }.build(Sense.MINIMIZE)
        val rays = listOf(1.0, -1.0).flatMap { s -> listOf(1e-15, -1e-15).map { doubleArrayOf(1.0, s, it) } }

        for (ray in rays) {
            assertTrue(floatFarkasRay(model, ray)?.isNotEmpty() == true, ray.toList().toString())
        }
    }

    @Test
    fun `a farkas ray meeting an open column should fold in the row that bounds it and stay citable`() {
        val model = refutedOpenColumnModel()
        val base = listOf(doubleArrayOf(1.0, 1.0), doubleArrayOf(1.0, -1.0)).first { floatFarkasRay(model, it) != null }

        val relaxation = LpRelaxation(model, intArrayOf(0, 1), BooleanArray(2), 0L, intArrayOf(0, 1), intArrayOf())
        val session = PropagationSession(Problem(0, 2, arrayOf(IntDomain(0, 1), IntDomain(0, 100)), arrayOf<Factor>()))

        val rays = listOf(1.0 + 1e-3, 1.0 - 1e-3).map { floatFarkasRay(model, doubleArrayOf(base[0], base[1] * it)) }

        assertTrue(
            rays.all {
                LpExplanation.infeasibilityClause(relaxation, assertNotNull(it), session, numericalMode = true) != null
            },
        )
    }

    @Test
    fun `refutesInBox should decline an open column whose cancellation cannot be decided in binary64`() {
        val large = 10_000_000_000_000_000L
        val model = LpBuilder().apply {
            val z = addFreeVar(0L, null)
            addRow(intArrayOf(z), longArrayOf(large), Relation.EQ, 1L)
            addRow(intArrayOf(z), longArrayOf(1L), Relation.EQ, 1L)
            addRow(intArrayOf(z), longArrayOf(-large - 1L), Relation.EQ, 0L)
        }.build(Sense.MINIMIZE)

        assertFalse(refutesInBox(model, FloatEvidenceModel(model), longArrayOf(1L, 1L, 1L)))
    }

    @Test
    fun `an integral farkas ray should be checked at the finite side its exact combination meets`() {
        val source = assertNotNull(singleRowLp(longArrayOf(1L), Relation.GE, -2_000_000L) {
            addFreeVar(-1_000_000L, null)
        }.authoritativeModel())
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        val refuted = listOf(1L, -1L).filter { refutesInBox(model, FloatEvidenceModel(model), longArrayOf(it)) }

        assertTrue(refuted.isEmpty())
    }

    @Test
    fun `integer ray combinations should retain wide and fractional coefficients exactly`() {
        val large = Long.MAX_VALUE
        val half = BigFraction.of(bigIntOf(1L), bigIntOf(2L))
        val zero = ExactLpNumber.of(0L)
        val source = exactModel(
            List(5) { exactColumn() },
            matrix = listOf(
                List(3) { ExactLpEntry(it, ExactLpNumber.of(large)) } + ExactLpEntry(3, ExactLpNumber.of(half)),
            ),
            rhs = LongArray(4),
            objective = ExactLpObjective(listOf(zero) + List(4) { zero }),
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
        val model = refutedOpenColumnModel()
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
        val bound = FloatDeductionCertificate.of(openColumnModel(), doubleArrayOf(5e-8))?.lowerBound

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
        val state = openColumnModel().authorityState()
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
        val model = singleRowLp(longArrayOf(2L, 2L), Relation.GE, 3L) {
            addVar(0L, 9L, cost = 1L)
            addVar(0L, 9L, cost = 1L)
        }
        val result = assertNotNull(RevisedSimplex(model).solve())

        val certificate = assertNotNull(FloatDeductionCertificate.of(model, result.duals))

        assertTrue(certificate.isIntegralObjective())
        assertEquals(emptyList(), certificate.integralObjectiveRows()?.toList())
        assertEquals(2.0, certificate.roundedLowerBound)
    }

    @Test
    fun `float integral objective detection should scan past eight global equality rows`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 10L)
            val z = addRealVar(0.0, 10.0, cost = 1.0)
            val auxiliaries = IntArray(10) { addRealVar(0.0, 10.0) }
            for (aux in auxiliaries) {
                addRealRow(intArrayOf(z, aux), doubleArrayOf(1.0, -1.0), Relation.EQ, 0.0)
            }
            addRealRow(intArrayOf(x, z), doubleArrayOf(-1.0, 1.0), Relation.EQ, 0.0)
        }.build(Sense.MINIMIZE)

        val certificate = assertNotNull(FloatDeductionCertificate.of(model, DoubleArray(11)))

        assertTrue(certificate.isIntegralObjective())
        assertEquals(listOf(10), certificate.integralObjectiveRows()?.toList())
    }

    @Test
    fun `nearly integral equality coefficients should not enable objective rounding`() {
        val lo = 1.0 / 65_536.0
        val big = 16_777_216.0
        val nearBig = big + 1.0 / 268_435_456.0
        val model = LpBuilder().apply {
            val y = addRealVar(lo, 1.0, cost = 1.0)
            val x = addVar(0L, 4_096L)
            val z = addVar(0L, 4_096L)
            addRealRow(intArrayOf(y, x, z), doubleArrayOf(1.0, -nearBig, big), Relation.EQ, 0.0)
        }.build(Sense.MINIMIZE)

        val certificate = assertNotNull(FloatDeductionCertificate.of(model, doubleArrayOf(0.0)))

        assertFalse(certificate.isIntegralObjective())
        assertNull(certificate.integralObjectiveRows())
        assertTrue(certificate.roundedLowerBound <= lo, "roundedLowerBound ${certificate.roundedLowerBound}")
    }

    // z - x >= 1 and z <= 0 for a binary x and an open z of at least 0.
    private fun refutedOpenColumnModel() = LpBuilder().apply {
        val x = addVar(0L, 1L)
        val z = addFreeVar(0L, null)
        addRow(intArrayOf(z, x), longArrayOf(1L, -1L), Relation.GE, 1L)
        addRow(intArrayOf(z), longArrayOf(1L), Relation.LE, 0L)
    }.build(Sense.MINIMIZE)

    // min x over z - u = 1e8 with z open above and u in [0, 1e8]: the row bounds z by 2e8 through u's upper side.
    private fun openColumnModel() = LpBuilder().apply {
        addVar(0L, 10L, cost = 1L)
        val z = addFreeVar(0L, null)
        val u = addVar(0L, 100_000_000L)
        addRow(intArrayOf(z, u), longArrayOf(1L, -1L), Relation.EQ, 100_000_000L)
    }.build(Sense.MINIMIZE)

    @Test
    fun `a missing open side should decline a numerical deduction certificate within rounding`() {
        val big = (1L shl 50).toDouble()
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = -(big + 1.0))
            val y = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = big)
            addRealRow(intArrayOf(x, y), doubleArrayOf(-1.0, 1.0), Relation.EQ, 0.0)
        }.build(Sense.MINIMIZE)

        assertNull(FloatDeductionCertificate.of(model, doubleArrayOf(big)))
    }

    @Test
    fun `reduced cost fixing should account for summation error in the step price`() {
        val big = (1L shl 50).toDouble()
        val model = LpBuilder().apply {
            val x = addVar(0L, 8L, cost = (1L shl 50) + 4L)
            val w = addRealVar(0.0, 8.0, cost = -2.125)
            val y = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = -big)
            val z = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = -big)
            addRealRow(intArrayOf(x, w), doubleArrayOf(1.0, -1.0), Relation.EQ, 0.0)
            addRealRow(intArrayOf(x, y, z), doubleArrayOf(1.0, -1.0, -1.0), Relation.EQ, 0.0)
        }.build(Sense.MINIMIZE)

        val certificate = assertNotNull(FloatDeductionCertificate.of(model, doubleArrayOf(2.125, big)))
        val steps = certificate.fixSteps(0, 15L, 0L)

        assertTrue(certificate.permitsMovement(0, 8L, 15L, 0L))
        assertTrue(steps == null || steps >= 8L, "expected at least 8 steps, got $steps")
    }

    @Test
    fun `floatDualVerdict should reject an unbounded basic column with nonzero binary64 dual residual`() {
        val model = LpBuilder().apply {
            val x = addFreeVar(0L, null, cost = -7505999378950827L)
            val y = addFreeVar(0L, null, cost = 5L)
            addRow(intArrayOf(x, y), longArrayOf(-(1L shl 52), 3L), Relation.EQ, 0L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.FIXED))
        val result = FloatLpResult(
            basis = basis,
            objective = 0.0,
            duals = doubleArrayOf(5.0 / 3.0),
            primal = doubleArrayOf(0.0, 0.0),
        )

        val verdict = floatDualVerdict(model, result)

        assertTrue(verdict != FloatDualVerdict.ACCEPTED, "expected refusal, got $verdict")
    }

    @Test
    fun `numericalLpUnboundedness should reject a direction that violates a model row`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = -1.0)
            val y = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = 0.0)
            val z = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = 0.0)
            addRealRow(intArrayOf(x, z), doubleArrayOf(1.0, -1.0), Relation.EQ, 0.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1e-8, 1.0), Relation.LE, 1.0)
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        val basis = Basis(
            intArrayOf(2, model.slackCol(1)),
            arrayOf(VarStatus.AT_LOWER, VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.FIXED, VarStatus.BASIC),
        )
        val origin = FloatLpResult(
            basis = basis,
            objective = 0.0,
            duals = doubleArrayOf(0.0, 0.0),
            primal = doubleArrayOf(0.0, 0.0, 0.0),
            exactState = model.exactState,
        )
        val recession = FloatLpRecession(origin, doubleArrayOf(1.0, 0.0, 1.0))
        val solver = object : UnsolvedLp() {
            override val lastTermination: LpFloatTermination = LpFloatTermination.UNBOUNDED_CANDIDATE
            override val solvedExactState: LpExactState? = model.exactState
            override val floatRecession: FloatLpRecession = recession
        }

        assertFalse(floatRecedes(model, recession.direction))
        assertNull(numericalLpUnboundedness(model, solver, null, { true }, ExecutionControl.Never, null))
    }

    @Test
    fun `floatDeductionCertificate should certify bound on open-sided column with non-dyadic cut duals`() {
        val model = LpBuilder().apply {
            val z = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = -1.0)
            val x1 = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = 0.0)
            val x2 = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = 0.0)
            val y1 = addVar(0L, 1L, cost = 0L)
            val y2 = addVar(0L, 1L, cost = 0L)
            addRealRow(
                intArrayOf(z, x1),
                doubleArrayOf(2.718281828459045, -1.4142135623730951),
                Relation.LE,
                0.5,
            )
            addRealRow(intArrayOf(x1, x2), doubleArrayOf(5.0, -5.0), Relation.LE, 0.0)
            addRealRow(intArrayOf(x2, y1, y2), doubleArrayOf(2.0, -1.0, -1.0), Relation.EQ, 0.0)
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        RevisedSimplex(model).use { simplex ->
            val sol = assertNotNull(simplex.solve())
            assertTrue(sol.optimal)
            val cert = assertNotNull(FloatDeductionCertificate.of(model, sol.duals))
            assertTrue(cert.lowerBound.isFinite())
            assertTrue(cert.lowerBound >= sol.objective - 1e-5)
            assertTrue(cert.lowerBound <= sol.objective + 1e-6)
        }
    }

    @Test
    fun `floatDeductionCertificate should certify a deep scrambled chain of open-sided columns`() {
        val depth = 12
        val chainOrder = intArrayOf(0, 10, 2, 8, 4, 6, 5, 7, 3, 9, 1, 11)
        val colOfHop = IntArray(depth)
        val model = LpBuilder().apply {
            for (hop in chainOrder) {
                colOfHop[hop] = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = if (hop == 0) -1.0 else 0.0)
            }
            val y1 = addVar(0L, 1L, cost = 0L)
            val y2 = addVar(0L, 1L, cost = 0L)
            addRealRow(
                intArrayOf(colOfHop[0], colOfHop[1]),
                doubleArrayOf(2.718281828459045, -1.4142135623730951),
                Relation.LE,
                0.5,
            )
            for (hop in 1 until depth - 1) {
                addRealRow(intArrayOf(colOfHop[hop], colOfHop[hop + 1]), doubleArrayOf(5.0, -5.0), Relation.LE, 0.0)
            }
            addRealRow(intArrayOf(colOfHop[depth - 1], y1, y2), doubleArrayOf(2.0, -1.0, -1.0), Relation.EQ, 0.0)
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        RevisedSimplex(model).use { simplex ->
            val sol = assertNotNull(simplex.solve())
            assertTrue(sol.optimal)
            var chargedWork = 0L
            val cert = assertNotNull(
                FloatDeductionCertificate.of(model, sol.duals, onWork = { chargedWork += it }),
            )
            assertTrue(chargedWork > 0L)
            assertTrue(cert.lowerBound.isFinite())
            assertTrue(cert.lowerBound >= sol.objective - 1e-5)
            assertTrue(cert.lowerBound <= sol.objective + 1e-6)
            var exhaustedWork = 0L
            val stopped = FloatDeductionCertificate.of(
                model,
                sol.duals,
                cancellation = ExecutionControl { exhaustedWork >= 1L },
                onWork = { exhaustedWork += it },
            )
            assertNull(stopped)
            assertTrue(exhaustedWork > 0L)
        }
    }

    @Test
    fun `citation free float deduction certificate matches bounds and reduced costs`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = -1.0)
            val y = addVar(0L, 4L, cost = 3L)
            val z = addVar(0L, 4L, cost = 5L)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, -2.0), Relation.LE, 0.0)
            addRealRow(intArrayOf(y, z), doubleArrayOf(1.0, 1.0), Relation.GE, 1.0)
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        RevisedSimplex(model).use { simplex ->
            val sol = assertNotNull(simplex.solve())
            val full = assertNotNull(FloatDeductionCertificate.of(model, sol.duals, retainCitations = true))
            val light = assertNotNull(FloatDeductionCertificate.of(model, sol.duals, retainCitations = false))

            assertEquals(full.lowerBound, light.lowerBound)
            assertEquals(full.continuousLowerBound, light.continuousLowerBound)
            assertEquals(full.roundedLowerBound, light.roundedLowerBound)
            for (j in 0 until model.numVars) {
                assertEquals(full.reducedCost(j), light.reducedCost(j))
            }
        }
    }

    @Test
    fun `uncited numerical refutation returns infeasible without folding a farkas ray`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 6L) { addVar(0L, 5L) }
        RevisedSimplex(model).use { simplex ->
            assertNull(simplex.solve())
            val uncited = assertNotNull(
                numericalLpRefutation(
                    model, simplex, result = null, cancellation = ExecutionControl.Never,
                    observer = null, citeRay = false,
                ),
            )
            assertEquals(LpVerdict.INFEASIBLE, uncited.verdict)
            assertTrue(assertNotNull(uncited.floatInfeasibility).isEmpty())
        }
    }
}

private const val UPPER_SIDE = 2
private const val BOTH_SIDES = 3
