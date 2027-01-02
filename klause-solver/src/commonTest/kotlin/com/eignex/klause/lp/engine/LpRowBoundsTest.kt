package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpRowBoundsTest {
    @Test
    fun `row projections should retain independent bounds across integral coordinates`() {
        val model = singleRowLp(longArrayOf(1L, 2L, 1L), Relation.LE, 4L) {
            addVar(0L, 5L)
            addVar(0L, 4L)
            addRealVar(0.0, 1.0)
        }.authorityWorkingModel()

        val bounds = mixedRowBounds(model)

        assertEquals(listOf(0, 1), bounds.map { it.column })
        assertEquals(listOf(4L, 2L), bounds.map { it.integerBound() })
    }

    @Test
    fun `integral valued real endpoints should preserve strict source coordinate projection`() {
        for (origin in listOf(0L, 3L)) {
            for (sign in listOf(-1.0, 1.0)) {
                for (strict in listOf(false, true)) {
                    val rhs = if (sign > 0.0) origin.toDouble() + 2.0 else -origin.toDouble()
                    val model = singleRealRowLp(doubleArrayOf(sign, 1.0), Relation.GE, rhs, strict = strict) {
                        addVar(origin, origin + 2L)
                        addRealVar(0.0, 1.0)
                    }.authorityWorkingModel()

                    val bound = mixedRowBounds(model).single()

                    assertEquals(sign < 0.0, bound.upper)
                    assertEquals(strict, bound.strict)
                    assertEquals(
                        origin + if (!strict) {
                            1L
                        } else if (sign > 0.0) {
                            2L
                        } else {
                            0L
                        },
                        bound.integerBound(),
                    )
                }
            }
        }
    }

    @Test
    fun `integral row products beyond Long should retain exact coordinate bounds`() {
        val zero = ExactLpNumber.of(0L)
        val wide = ExactLpNumber.of(Long.MAX_VALUE)
        val source = ExactLpModel(
            List(2) { listOf(ExactLpEntry(0, wide)) },
            listOf(wide),
            listOf(exactColumn(0L, 3L), exactColumn(0L, 1L, integral = false), exactColumn(0L)),
            listOf(ExactLpRow()),
            ExactLpObjective(List(3) { zero }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        val bound = mixedRowBounds(model).single()

        assertTrue(bound.upper)
        assertEquals(1L, bound.integerBound())
    }

    @Test
    fun `signed row accumulator overflow should retain exact rational projection`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val wide = ExactLpNumber.of(Long.MAX_VALUE)
        val source = exactModel(
            listOf(exactColumn(0L, 2L)) +
                List(3) { ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(wide)), integral = false) } +
                exactColumn(0L),
            matrix = List(4) { column -> listOf(ExactLpEntry(0, if (column == 0) one else wide)) },
            rhs = longArrayOf(1L),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        val bound = mixedRowBounds(model).single()

        assertTrue(bound.upper)
        assertEquals(1L, bound.integerBound())
    }

    @Test
    fun `mixed rows should project fractional real endpoints onto both integer bound directions`() {
        for (sign in listOf(-1.0, 1.0)) {
            val model = singleRealRowLp(doubleArrayOf(sign, 1.0), Relation.GE, if (sign > 0.0) 0.75 else -0.25) {
                addVar(0L, 1L, cost = 2L)
                addRealVar(0.0, 0.25, cost = 0.5)
            }.authorityWorkingModel()

            val bounds = mixedRowBounds(model)

            val bound = bounds.single()
            assertEquals(0, bound.column)
            assertEquals(sign < 0.0, bound.upper)
            assertEquals(if (sign > 0.0) 1L else 0L, bound.integerBound())
            assertTrue(bound.belongsTo(model))
        }
    }

    @Test
    fun `strict row endpoints should exclude an equal integer coordinate`() {
        val model = singleRealRowLp(doubleArrayOf(1.0, 1.0), Relation.GE, 1.25, strict = true) {
            addVar(0L, 2L)
            addRealVar(0.0, 0.25)
        }.authorityWorkingModel()

        val bound = mixedRowBounds(model).single()

        assertTrue(bound.strict)
        assertEquals(BigFraction.ONE, bound.value)
        assertEquals(2L, bound.integerBound())
    }

    @Test
    fun `an absent supporting real endpoint should not use the working probe bound`() {
        val model = singleRealRowLp(doubleArrayOf(1.0, 1.0), Relation.GE, 0.75) {
            addVar(0L, 1L)
            addRealVar(null, null)
        }.authorityWorkingModel()

        val bounds = mixedRowBounds(model)

        assertTrue(bounds.isEmpty())
    }

    @Test
    fun `row certificates should not cross supporting bound rollback`() {
        val source = assertNotNull(singleRealRowLp(doubleArrayOf(1.0, 1.0), Relation.GE, 0.75) {
            addVar(0L, 1L)
            addRealVar(0.0, 1.0)
        }.authoritativeModel())
        val trail = LpBoundTrail(source)
        assertTrue(trail.push())
        assertTrue(
            trail.assertBound(
                1,
                true,
                ExactLpSide(ExactLpNumber.of(assertNotNull(BigFraction.ofDouble(0.25)))),
                7L,
            ),
        )
        val child = assertNotNull(trail.state.toWorkingModel())
        val bound = mixedRowBounds(child).single()
        assertTrue(trail.pop(0))

        assertFalse(bound.belongsTo(assertNotNull(trail.state.toWorkingModel())))
    }

    @Test
    fun `wide row arithmetic should deduce bounds when funded and withhold under tight meter`() {
        val model = singleRealRowLp(doubleArrayOf(1.0e40, 1.0), Relation.GE, 0.75e40) {
            addVar(0L, 1L)
            addRealVar(0.0, 0.25)
        }.authorityWorkingModel()

        val funded = mixedRowBounds(model)
        val capped = mixedRowBounds(model, meter = MixedCertificateMeter(ExecutionControl.Never, maxScalarBits = 128))

        assertTrue(funded.any { it.column == 0 && !it.upper && it.integerBound() == 1L })
        assertTrue(capped.isEmpty())
    }
}
