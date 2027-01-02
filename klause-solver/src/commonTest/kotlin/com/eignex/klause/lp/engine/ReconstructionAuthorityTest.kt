package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull

class ReconstructionAuthorityTest {
    @Test
    fun `a shared matrix should read current bounds and objective`() {
        val column = exactColumn(-1L, 4L)
        val source = exactModel(
            listOf(column, exactColumn(0L)), rhs = longArrayOf(6L),
            matrix = listOf(exactEntries(3L)), costs = longArrayOf(2L, 0L),
        )
        ReconstructionAuthority(assertNotNull(LpExactState(source).toWorkingModel()), ReconstructionMeter())
        val changed = source.copy(
            rhs = listOf(ExactLpNumber.of(4L)),
            columns = listOf(column.copy(bounds = exactColumn(0L, 3L).bounds), source.column(1)),
            objective = ExactLpObjective(
                listOf(ExactLpNumber.of(5L), ExactLpNumber.of(0L)), constant = ExactLpNumber.of(5L),
            ),
        )

        val current = ReconstructionAuthority(assertNotNull(LpExactState(changed).toWorkingModel()),
            ReconstructionMeter())

        assertEquals(BigFraction.ZERO, current.bounds[0].lower?.number?.value)
        assertEquals(BigFraction.ofLong(3L), current.bounds[0].upper?.number?.value)
        assertEquals(listOf(BigFraction.ofLong(4L)), current.rhs)
        assertEquals(BigFraction.ofLong(5L), current.costs[0])
        assertEquals(BigFraction.ofLong(5L), current.constant)
    }

    @Test
    fun `an interrupted capture should leave later full admission intact`() {
        val source = assertNotNull(LpBuilder().apply {
            addVar(0L, 5L)
            addRow(intArrayOf(0), longArrayOf(3L), Relation.LE, 7L)
            addRow(intArrayOf(0), longArrayOf(2L), Relation.LE, 5L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        assertFailsWith<ReconstructionStop> {
            ReconstructionAuthority(model, ReconstructionMeter(ReconstructionLimits(maxEntries = 1)))
        }

        val completed = ReconstructionAuthority(model, ReconstructionMeter())

        assertEquals(listOf(0 to BigFraction.ofLong(3L), 1 to BigFraction.ofLong(2L)), completed.matrix[0])
        assertEquals(listOf(0 to BigFraction.ONE), completed.matrix[1])
        assertEquals(listOf(1 to BigFraction.ONE), completed.matrix[2])
    }

    @Test
    fun `an appended row should read its new matrix after an earlier capture`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0L, 5L) }
            .build(Sense.MINIMIZE).authoritativeModel())
        ReconstructionAuthority(assertNotNull(LpExactState(source).toWorkingModel()), ReconstructionMeter())
        val appended = source.appendScopedRows(emptyList(), listOf(scopedRow(1L, 0 to 3L, rhs = 7L)))

        val current = ReconstructionAuthority(assertNotNull(LpExactState(appended).toWorkingModel()),
            ReconstructionMeter())

        assertEquals(listOf(listOf(0 to BigFraction.ofLong(3L)), listOf(0 to BigFraction.ONE)), current.matrix)
    }
}
