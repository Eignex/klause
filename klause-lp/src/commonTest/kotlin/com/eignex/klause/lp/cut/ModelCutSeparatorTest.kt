package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.NumericalRounding
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ModelCutSeparatorTest {

    @Test
    fun `an exact cut over two rows joined by a continuous column should list its columns ascending`() {
        // 2a + y <= 3 and 2b - y <= 0 add up to 2a + 2b <= 3, which rounds to a + b <= 1.
        val y = 0
        val b = 2
        val a = 17
        val matrix = List(18) { column ->
            when (column) {
                y -> listOf(ExactLpEntry(0, ExactLpNumber.of(1L)), ExactLpEntry(1, ExactLpNumber.of(-1L)))
                b -> listOf(ExactLpEntry(1, ExactLpNumber.of(2L)))
                a -> listOf(ExactLpEntry(0, ExactLpNumber.of(2L)))
                else -> emptyList()
            }
        }
        val model = ExactLpModel(
            matrix = matrix,
            rhs = listOf(ExactLpNumber.of(3L), ExactLpNumber.of(0L)),
            columns = List(20) {
                ExactLpColumn(
                    ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))),
                    integral = it == a || it == b,
                )
            },
            rows = List(2) { ExactLpRow(global = true) },
            objective = ExactLpObjective(List(20) { ExactLpNumber.of(0L) }),
        )
        val primal = DoubleArray(18)
        primal[y] = 1.5
        primal[a] = 0.75
        primal[b] = 0.75

        val cuts = ModelCutSeparator.separate(
            exactModel = model,
            lpModel = null,
            basis = null,
            primal = primal,
            numericalMode = false,
            globalBoundsOnly = true,
        )

        assertEquals(listOf(b, a), cuts.first { it.columns.size == 2 && y !in it.columns }.columns.toList())
    }

    @Test
    fun `a numerical cut over two rows joined by an open-sided continuous column should separate`() {
        // 2a + y <= 3 and 2b - y <= 0 with open-above continuous y >= 0 add up to 2a + 2b <= 3 -> a + b <= 1.
        val y = 0
        val a = 1
        val b = 2
        val model = ExactLpModel(
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.of(1L)), ExactLpEntry(1, ExactLpNumber.of(-1L))),
                listOf(ExactLpEntry(0, ExactLpNumber.of(2L))),
                listOf(ExactLpEntry(1, ExactLpNumber.of(2L))),
            ),
            rhs = listOf(ExactLpNumber.of(3L), ExactLpNumber.of(0L)),
            columns = List(5) {
                ExactLpColumn(
                    ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))),
                    integral = it == a || it == b,
                )
            },
            rows = List(2) { ExactLpRow(global = true) },
            objective = ExactLpObjective(List(5) { ExactLpNumber.of(0L) }),
        )
        val primal = doubleArrayOf(1.5, 0.75, 0.75)

        val cuts = ModelCutSeparator.separate(
            exactModel = model,
            lpModel = null,
            basis = null,
            primal = primal,
            numericalMode = true,
            globalBoundsOnly = true,
        )

        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        val lpLhs = cut.columns.indices.sumOf { cut.coefficients[it] * primal[cut.columns[it]] }
        assertTrue(lpLhs > cut.rhs + 1e-6)
        for (pt in listOf(
            doubleArrayOf(0.0, 0.0, 0.0),
            doubleArrayOf(1.0, 1.0, 0.0),
            doubleArrayOf(2.0, 0.0, 1.0),
        )) {
            val lhs = cut.columns.indices.sumOf { cut.coefficients[it] * pt[cut.columns[it]] }
            assertTrue(lhs <= cut.rhs + 1e-6)
        }
    }

    @Test
    fun `numerical MIR should not cut off an integer point when a scaled coefficient is near zero`() {
        val d = 1L shl 55
        val w = 1L shl 42
        val model = ExactLpModel(
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.of(-1L))),
                listOf(ExactLpEntry(0, ExactLpNumber.of(d))),
            ),
            rhs = listOf(ExactLpNumber.of(d - w)),
            columns = listOf(
                ExactLpColumn(
                    ExactLpBounds(
                        lower = ExactLpSide(ExactLpNumber.of(0L)),
                        upper = ExactLpSide(ExactLpNumber.of(w)),
                    ),
                    integral = true,
                ),
                ExactLpColumn(
                    ExactLpBounds(
                        lower = ExactLpSide(ExactLpNumber.of(0L)),
                        upper = ExactLpSide(ExactLpNumber.of(2L)),
                    ),
                    integral = true,
                ),
                ExactLpColumn(
                    ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))),
                    integral = false,
                ),
            ),
            rows = listOf(ExactLpRow(global = true)),
            objective = ExactLpObjective(listOf(ExactLpNumber.of(1L), ExactLpNumber.of(-1L), ExactLpNumber.of(0L))),
        )
        val primal = doubleArrayOf(0.0, 1.0 - w.toDouble() / d.toDouble())

        val cuts = ModelCutSeparator.separate(
            exactModel = model,
            lpModel = null,
            basis = null,
            primal = primal,
            numericalMode = true,
            globalBoundsOnly = true,
        )

        val feasible = doubleArrayOf(w.toDouble(), 1.0)
        for (cut in cuts) {
            val lhs = cut.columns.indices.sumOf { cut.coefficients[it] * feasible[cut.columns[it]] }
            assertTrue(lhs <= cut.rhs + 1e-9, "cut violated feasible integer point: lhs=$lhs rhs=${cut.rhs}")
        }
    }

    @Test
    fun `numerical MIR rounding should round outward when a negative coefficient is close to zero`() {
        val d = (1L shl 55).toDouble()
        val w = (1L shl 42).toDouble()
        val rounding = assertNotNull(NumericalRounding.of(1.0 - w / d, maxFloor = 1e9, minFraction = 1e-4))

        val alpha = rounding.round(-1.0 / d, integral = true)

        assertTrue(alpha <= -1.0 / w, "expected alpha <= ${-1.0 / w}, got $alpha")
    }
}
