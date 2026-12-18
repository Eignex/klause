package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpModelTest {
    @Test
    fun `compact builders decline greater than rows with unrepresentable orientation`() {
        for ((coefficient, bound) in listOf(1L to Long.MIN_VALUE, Long.MIN_VALUE to 0L)) {
            val builder = LpBuilder().apply {
                val x = addVar(0L, 1L)
                addRow(intArrayOf(x), longArrayOf(coefficient), Relation.GE, bound)
            }

            assertFailsWith<CheckedLongOverflowException> { builder.build(Sense.MINIMIZE) }
        }
    }

    @Test
    fun `floating builders preserve greater than rows outside the compact orientation range`() {
        val builder = LpBuilder().apply {
            val x = addVar(-1L, 1L)
            addRealVar(0.0, 1.0)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, Long.MIN_VALUE)
            addRow(intArrayOf(x), longArrayOf(Long.MIN_VALUE), Relation.GE, 0L)
        }

        val model = builder.build(Sense.MINIMIZE)

        assertEquals(
            BigFraction.of(bigIntOf(Long.MAX_VALUE) + BIG_ONE, BIG_ONE),
            assertNotNull(model.doubleView).exactRhs(0),
        )
        val column = ArrayList<Pair<Int, Double>>()
        model.forEachInColumnD(0) { row, value -> column.add(row to value) }
        assertEquals(listOf(0 to -1.0, 1 to -Long.MIN_VALUE.toDouble()), column)
    }

    @Test
    fun `builder source bounds should preserve open sides and exact mixed endpoints`() {
        val builder = LpBuilder().apply {
            addVar(2L, 5L)
            addFreeVar(null, 7L)
            addOpenAboveVar(-3L)
            addRealVar(0.1, 0.3)
            addRealVar(null, null)
        }
        val expectedLower = listOf(
            BigFraction.ofLong(2L),
            null,
            BigFraction.ofLong(-3L),
            BigFraction.ofDouble(0.1),
            null,
        )
        val expectedUpper = listOf(
            BigFraction.ofLong(5L),
            BigFraction.ofLong(7L),
            null,
            BigFraction.ofDouble(0.3),
            null,
        )
        val bounds = List(builder.varCount) { builder.sourceBounds(it) }
        val model = builder.build(Sense.MINIMIZE)

        for (column in bounds.indices) {
            assertEquals(expectedLower[column], bounds[column].lower?.number?.value)
            assertEquals(expectedUpper[column], bounds[column].upper?.number?.value)
            val normalized = model.exactBounds(column)
            val origin = model.exactShift(column)
            assertEquals(expectedLower[column], normalized.lower?.let { it.number.value + origin })
            assertEquals(expectedUpper[column], normalized.upper?.let { it.number.value + origin })
        }
    }

    @Test
    fun `objective helpers should clear every previous structural and logical cost`() {
        val source = LpBuilder().apply {
            addVar(0L, 2L, cost = 7L)
            addVar(0L, 2L, cost = 11L)
            addRow(intArrayOf(0, 1), longArrayOf(1L, 1L), Relation.LE, 2L)
        }.build(Sense.MINIMIZE)
        source.cost[2] = 13L

        val single = source.withSingleColumnObjective(1, -1L)
        val row = source.withRowObjective(intArrayOf(0), longArrayOf(3L))

        assertContentEquals(longArrayOf(0L, -1L, 0L), single.cost)
        assertContentEquals(longArrayOf(3L, 0L, 0L), row.cost)
        assertContentEquals(longArrayOf(7L, 11L, 13L), source.cost)
    }

    @Test
    fun `mixed rows should preserve coalescing native bounds and maximizing costs`() {
        val model = LpBuilder().apply {
            val x = addVar(2L, 7L, cost = 3L)
            val y = addRealVar(-1.0, 2.5, cost = -0.5)
            addRealRow(intArrayOf(x, x, y), doubleArrayOf(2.0, -1.0, 0.5), Relation.GE, 4.0)
            addRow(intArrayOf(x, x), longArrayOf(3L, -1L), Relation.EQ, 6L)
        }.build(Sense.MAXIMIZE)

        val view = assertNotNull(model.doubleView)

        assertContentEquals(intArrayOf(0, 2, 3), view.colPtr)
        assertContentEquals(intArrayOf(0, 1, 0), view.rowIdx)
        assertContentEquals(doubleArrayOf(-1.0, 2.0, -0.5), view.colVal)
        assertContentEquals(doubleArrayOf(-4.0, 6.0), view.rhs)
        assertContentEquals(doubleArrayOf(-3.0, 0.5, 0.0, 0.0), view.cost)
        assertContentEquals(doubleArrayOf(2.0, -1.0, 0.0, 0.0), view.lower)
        assertContentEquals(doubleArrayOf(7.0, 2.5, 0.0, 0.0), view.upper)
        assertContentEquals(doubleArrayOf(0.0, 0.0), view.loShift)
        assertEquals(0.0, view.objConstant)
    }

    @Test
    fun `a ranged compact row should bound its logical slack by its width`() {
        val builder = LpBuilder()
        val x = builder.addVar(2L, 7L)
        assertTrue(builder.addRange(intArrayOf(x), longArrayOf(1L), 3L, 5L))

        val model = builder.build(Sense.MINIMIZE)

        assertEquals(1, model.m)
        assertEquals(5L, model.rhs.single())
        assertEquals(BigFraction.ofLong(2L), model.exactBounds(model.slackCol(0)).upper?.number?.value)
    }

    @Test
    fun `rebind should preserve an exact ranged slack width that rounded to binary64`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 7L)
            addRealRange(
                intArrayOf(x), doubleArrayOf(1.0), -1.0, 10_000_000_000_000_000.0, preserveFloatSides = false,
            )
        }.build(Sense.MINIMIZE)
        val expected = BigFraction.ofLong(10_000_000_000_000_001L)

        val rebound = model.rebind(longArrayOf(0L), longArrayOf(2L))

        assertEquals(expected, rebound.exactBounds(rebound.slackCol(0)).upper?.number?.value)
    }

    @Test
    fun `a numerical range should retain its lower endpoint when the boxed form rounds`() {
        for ((origin, lower) in listOf(-2.0 to -1.0, -3.0 to 0.0)) {
            val model = LpBuilder().apply {
                val x = addRealVar(origin, 1e16, cost = 1.0)
                addRealRange(intArrayOf(x), doubleArrayOf(1.0), lower, 1e16)
            }.build(Sense.MINIMIZE)

            val result = solveLp(model)

            assertEquals(FloatLpStatus.OPTIMAL, result.status)
            assertEquals(lower, result.primal(0), 1e-8)
        }
    }

    @Test
    fun `floating columns should retain row order across empty and cancelled entries`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, 2.0)
            val empty = addRealVar(0.0, 2.0)
            val z = addRealVar(0.0, 2.0)
            addRealRow(intArrayOf(z, empty, x, empty, z), doubleArrayOf(0.25, 4.0, 1.5, -4.0, 0.5), Relation.GE, 0.0)
            addRealRow(intArrayOf(), doubleArrayOf(), Relation.LE, 0.0)
            addRealRow(intArrayOf(z, x, empty), doubleArrayOf(2.5, 3.5, -0.0), Relation.EQ, 0.0)
        }.build(Sense.MINIMIZE)

        val view = assertNotNull(model.doubleView)
        assertContentEquals(intArrayOf(0, 2, 2, 4), view.colPtr)
        assertContentEquals(intArrayOf(0, 2, 0, 2), view.rowIdx)
        assertContentEquals(doubleArrayOf(-1.5, 3.5, -0.75, 2.5), view.colVal)
        val rows = assertNotNull(view.rowMajor)
        assertContentEquals(intArrayOf(0, 2, 2, 4), rows.index.rowPtr)
        assertContentEquals(intArrayOf(0, 2, 0, 2), rows.index.colIdx)
        assertContentEquals(doubleArrayOf(-1.5, -0.75, 3.5, 2.5), rows.values)
        assertFalse(view.inexactCoefficients)
    }

    @Test
    fun `a floating duplicate sum should retain rounding even when it cancels`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, 2.0)
            val y = addRealVar(0.0, 2.0)
            val large = 9_007_199_254_740_992.0
            addRealRow(
                intArrayOf(x, y, x, y, x, y),
                doubleArrayOf(large, large, 1.0, -large, -large, 1.0),
                Relation.LE,
                0.0,
            )
        }.build(Sense.MINIMIZE)

        val view = assertNotNull(model.doubleView)
        assertContentEquals(intArrayOf(0, 0, 1), view.colPtr)
        assertContentEquals(intArrayOf(0), view.rowIdx)
        assertContentEquals(doubleArrayOf(1.0), view.colVal)
        assertTrue(view.inexactCoefficients)
    }

    @Test
    fun `installed cuts should retain exact unshifted right side in canonical column order`() {
        val model = LpBuilder().apply {
            val x = addRealVar(1.0, 2.0)
            val y = addRealVar(1.0, 2.0)
            val z = addRealVar(1.0, 2.0)
            val large = 1L shl 53
            addRow(Cut(intArrayOf(y, z, x), longArrayOf(large, 1L, -large), Relation.LE, 0L))
        }.build(Sense.MINIMIZE)

        assertEquals(0.0, assertNotNull(model.doubleView).rhs.single())
    }

    @Test
    fun `installed cuts should coalesce duplicate integer coefficients before floating conversion`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, 2.0)
            val y = addRealVar(0.0, 2.0)
            val large = 1L shl 53
            addRow(Cut(intArrayOf(x, y, x, x), longArrayOf(large, 2L, 1L, -large), Relation.LE, 0L))
        }.build(Sense.MINIMIZE)

        assertContentEquals(doubleArrayOf(1.0, 2.0), assertNotNull(model.doubleView).colVal)
    }

    @Test
    fun `integer columns should retain row order through duplicate cancellation`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 2L)
            val y = addVar(0L, 2L)
            val z = addVar(0L, 2L)
            addRow(intArrayOf(z, x, y, z, y, y), longArrayOf(4L, 2L, 3L, -4L, -3L, 1L), Relation.GE, 0L)
            addRow(intArrayOf(y, x, z), longArrayOf(5L, 0L, -6L), Relation.EQ, 0L)
        }.build(Sense.MINIMIZE)

        assertContentEquals(intArrayOf(0, 1, 3, 4), model.csc.colPtr)
        assertContentEquals(intArrayOf(0, 0, 1, 1), model.csc.rowIdx)
        assertContentEquals(longArrayOf(-2L, -1L, 5L, -6L), model.csc.colVal)
        val rows = assertNotNull(model.csc.rowMajor)
        assertContentEquals(intArrayOf(0, 2, 4), rows.index.rowPtr)
        assertContentEquals(intArrayOf(0, 1, 1, 2), rows.index.colIdx)
        assertContentEquals(longArrayOf(-2L, -1L, 5L, -6L), rows.values)
    }

    @Test
    fun `integer coalescing should reject an overflowing prefix before cancellation`() {
        val builder = LpBuilder()
        val column = builder.addVar(0L, 2L)

        assertFailsWith<CheckedLongOverflowException> {
            builder.addRow(IntArray(4) {
                column
            }, longArrayOf(Long.MAX_VALUE, 1L, -Long.MAX_VALUE, -1L), Relation.LE, 0L)
        }
    }

    @Test
    fun `integer rhs shifts should follow canonical column order regardless of map order`() {
        val builder = LpBuilder().apply {
            val positive = addVar(1L, 1L)
            val negative = addVar(-1L, -1L)
            addRow(linkedMapOf(negative to 1L, positive to 1L), Relation.LE, Long.MAX_VALUE)
        }

        val model = builder.build(Sense.MINIMIZE)

        assertEquals(Long.MAX_VALUE, model.rhs.single())
    }

    @Test
    fun `IEEE recenter should not erase source authority by deriving integral values`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val model = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, one))),
            listOf(ExactLpNumber.ofIeee(2.0)),
            listOf(
                ExactLpColumn(
                    ExactLpBounds(
                        ExactLpSide(ExactLpNumber.ofIeee(1.0)),
                        ExactLpSide(ExactLpNumber.ofIeee(3.0)),
                    ),
                ),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(one, zero), ExactLpNumber.ofIeee(0.0)),
        )

        assertFailsWith<IllegalArgumentException> { model.recentered(listOf(one)) }
        assertTrue(model.sameAuthority(model.recentered(listOf(zero))))
        assertEquals(2.0.toRawBits(), model.rhs(0).ieeeBits)
        assertNull(model.toIntegerModel())
        assertNotNull(exactLpStateKey(model))
    }

    @Test
    fun `nonintegral values in any numeric slot should decline the integer model conversion`() {
        val zero = ExactLpNumber.of(0L)
        val third = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(3)))
        val huge = ExactLpNumber.of(BigFraction.of(BIG_ONE shl 80, BIG_ONE))
        for (value in listOf(third, huge, ExactLpNumber.ofIeee(0.1))) {
            for (slot in 0..5) {
                val model = ExactLpModel(
                    listOf(listOf(ExactLpEntry(0, if (slot == 0) value else ExactLpNumber.of(1L)))),
                    listOf(if (slot == 1) value else zero),
                    listOf(
                        ExactLpColumn(
                            ExactLpBounds(ExactLpSide(zero), ExactLpSide(if (slot == 2) value else zero)),
                            if (slot == 3) value else zero,
                        ),
                        ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
                    ),
                    listOf(ExactLpRow()),
                    ExactLpObjective(
                        listOf(if (slot == 4) value else zero, zero),
                        if (slot == 5) value else zero,
                    ),
                )

                assertNull(model.toIntegerModel(), "slot $slot")
                assertNotNull(exactLpStateKey(model))
                assertTrue(model.sameAuthority(model.copy()))
            }
        }
    }

    @Test
    fun `source metadata and objective units should participate in exact authority`() {
        val zero = ExactLpNumber.of(0L)
        val model = ExactLpModel(
            listOf(emptyList()),
            listOf(zero),
            listOf(ExactLpColumn(ExactLpBounds()), ExactLpColumn(ExactLpBounds())),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(zero, zero)),
        )
        val variants = listOf(
            model.copy(columns = listOf(model.column(0).copy(tag = 7), model.column(1))),
            model.copy(columns = listOf(model.column(0).copy(integral = false), model.column(1))),
            model.copy(rows = listOf(ExactLpRow(strict = true))),
            model.copy(rows = listOf(ExactLpRow(global = false, premises = ExactLpPremises(emptyList(), listOf(7))))),
            model.copy(objective = ExactLpObjective(listOf(zero, zero), scale = ExactLpNumber.of(2L))),
            model.copy(objective = ExactLpObjective(listOf(zero, zero), externalConstant = ExactLpNumber.of(1L))),
            model.copy(objective = ExactLpObjective(listOf(zero, zero), sense = Sense.MAXIMIZE)),
            ExactLpModel(
                listOf(emptyList()),
                listOf(zero),
                listOf(model.column(0).copy(origin = ExactLpNumber.ofIeee(-0.0)), model.column(1)),
                listOf(ExactLpRow()),
                model.objective,
            ),
        )

        for (variant in variants) assertFalse(model.sameAuthority(variant))
    }

    @Test
    fun `exact authority should retain rationals and large integers across copies`() {
        val values = listOf(
            BigFraction.of(BIG_ONE, bigIntOf(3)),
            BigFraction.ofLong(9007199254740992L),
            BigFraction.ofLong(9007199254740993L),
            BigFraction.of(BIG_ONE shl 80, BIG_ONE),
        )
        for (value in values) {
            val number = ExactLpNumber.of(value)
            val model = ExactLpModel(
                listOf(listOf(ExactLpEntry(0, number))),
                listOf(number),
                listOf(ExactLpColumn(ExactLpBounds(upper = ExactLpSide(number))), ExactLpColumn(ExactLpBounds())),
                listOf(ExactLpRow()),
                ExactLpObjective(listOf(number, ExactLpNumber.of(0L)), number),
            )

            val copy = model.copy()

            assertTrue(model.sameAuthority(copy))
            assertEquals(value, copy.entries(0).single().number.value)
            assertEquals(value, copy.rhs(0).value)
            assertEquals(value, copy.column(0).bounds.upper?.number?.value)
            assertEquals(value, copy.objective.cost(0).value)
            assertNull(copy.toIntegerModel())
        }
    }

    @Test
    fun `binary input should retain its raw bits and differ from decimal authority`() {
        val binary = ExactLpNumber.ofIeee(0.1)
        val decimal = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(10)))
        val negativeZero = ExactLpNumber.ofIeee(-0.0)

        assertFalse(binary.value == decimal.value)
        assertEquals(0.1.toRawBits(), binary.ieeeBits)
        assertEquals(BigFraction.ZERO, negativeZero.value)
        assertEquals((-0.0).toRawBits(), negativeZero.ieeeBits)
        assertFalse(negativeZero == ExactLpNumber.ofIeee(0.0))
        for (value in listOf(Double.NaN, Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY)) {
            assertFailsWith<IllegalArgumentException> { ExactLpNumber.ofIeee(value) }
        }
    }

    @Test
    fun `bounds sharing a double should not be exactly fixed`() {
        val one = ExactLpNumber.of(1L)
        val next = ExactLpNumber.of(BigFraction.ONE + BigFraction.of(BIG_ONE, BIG_ONE shl 54))
        val bounds = ExactLpBounds(ExactLpSide(one), ExactLpSide(next))

        assertEquals(one.value.toDouble(), next.value.toDouble())
        assertTrue(bounds.consistent)
        assertFalse(bounds.fixed)
    }

    @Test
    fun `recenter should preserve source equations and both objective constants`() {
        val zero = ExactLpNumber.of(0L)
        val third = ExactLpNumber.of(BigFraction.of(BIG_ONE, bigIntOf(3)))
        val model = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(2L)))),
            listOf(ExactLpNumber.of(10L)),
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(9L)))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ),
            listOf(ExactLpRow(strict = true)),
            ExactLpObjective(
                listOf(ExactLpNumber.of(3L), zero),
                ExactLpNumber.of(5L),
                ExactLpNumber.of(2L),
                ExactLpNumber.of(7L),
                Sense.MAXIMIZE,
            ),
        )

        val next = model.recentered(listOf(third))
        val oldPoint = listOf(BigFraction.ONE, BigFraction.ofLong(8L))
        val newPoint = listOf(BigFraction.ONE - third.value, BigFraction.ofLong(8L))

        assertEquals(model.objective.sourceValue(oldPoint), next.objective.sourceValue(newPoint))
        assertEquals(BigFraction.ofLong(-11L), next.objective.sourceValue(newPoint))
        assertEquals(BigFraction.ofLong(10L) - third.value * BigFraction.ofLong(2L), next.rhs(0).value)
        assertEquals(third.value.negated(), next.column(0).bounds.lower?.number?.value)
        assertEquals(ExactLpNumber.of(6L), next.objective.constant)
        assertEquals(ExactLpNumber.of(7L), next.objective.externalConstant)
        assertTrue(next.row(0).strict)
        assertFalse(model.sameAuthority(next))
    }

    @Test
    fun `snapshots should own their lists and bridge arrays`() {
        val zero = ExactLpNumber.of(0L)
        val entries = mutableListOf(ExactLpEntry(0, ExactLpNumber.of(2L)))
        val rhs = mutableListOf(ExactLpNumber.of(8L))
        val costs = mutableListOf(ExactLpNumber.of(3L), zero)
        val premises = mutableListOf(ExactLpPremise(4, true, ExactLpNumber.of(9L)))
        val model = ExactLpModel(
            listOf(entries),
            rhs,
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(4L)))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ),
            listOf(ExactLpRow(global = false, premises = ExactLpPremises(premises))),
            ExactLpObjective(costs),
        )
        val copy = model.copy()
        val integer = assertNotNull(model.toIntegerModel())

        entries.clear()
        rhs[0] = zero
        costs[0] = zero
        premises.clear()
        integer.csc.colVal[0] = -100L
        integer.rowPremises[0]!!.thresholds[0] = -100L

        assertTrue(model.sameAuthority(copy))
        val fresh = assertNotNull(model.toIntegerModel())
        assertEquals(2L, fresh.csc.colVal[0])
        assertEquals(8L, fresh.rhs[0])
        assertEquals(3L, fresh.cost[0])
        assertEquals(9L, fresh.rowPremises[0]!!.thresholds[0])
    }

    @Test
    fun `a Farkas ray should be checked against the exact shift where binary64 rounds it`() {
        // A + U + B + V >= 0 over B in [-4.2e18, -4e18]: shifting by B's lower bound puts 4.2e18 + 300 on the
        // right-hand side, which binary64 rounds up by 212 — enough to make the feasible model look infeasible.
        for ((vUpper, infeasible) in listOf(-100.0 to false, -250.0 to true)) {
            val model = LpBuilder().apply {
                val a = addRealVar(0.0, 4e18, cost = 1.0)
                val u = addRealVar(0.0, 200.0)
                val b = addRealVar(-4.2e18, -4e18)
                val v = addRealVar(-300.0, vUpper)
                addRealRow(intArrayOf(a, u, b, v), doubleArrayOf(1.0, 1.0, 1.0, 1.0), Relation.GE, 0.0)
            }.build(Sense.MINIMIZE)

            assertEquals(infeasible, sourceFarkasValid(model, longArrayOf(-1L)), "V <= $vUpper")
        }
    }

    @Test
    fun `native column bounds should solve free and open below columns without splitting`() {
        val bounded = LpBuilder().apply {
            val x = addFreeVar(null, -2L, cost = 1L)
            val y = addRealVar(null, null, cost = 2.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.GE, -10.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(-1.0, 1.0), Relation.GE, -4.0)
        }.build(Sense.MINIMIZE)

        assertEquals(2, bounded.n)
        assertEquals(2, bounded.m)
        val result = assertNotNull(RevisedSimplex(bounded).solve())
        assertEquals(-3.0, result.primal[0], 1e-7)
        assertEquals(-7.0, result.primal[1], 1e-7)
        assertEquals(-17.0, result.objective, 1e-7)

        val unbounded = LpBuilder().apply {
            val x = addFreeVar(null, 5L, cost = 1L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.LE, 3L)
        }.build(Sense.MINIMIZE)
        val solver = RevisedSimplex(unbounded)
        assertNull(solver.solve())
        assertEquals(LpFloatTermination.UNBOUNDED_CANDIDATE, solver.lastTermination)

        val infeasible = LpBuilder().apply {
            val x = addFreeVar(null, -2L)
            addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, -1L)
        }.build(Sense.MINIMIZE)
        assertNotNull(integerFarkasRay(infeasible, doubleArrayOf(-1.0)))
    }
}
