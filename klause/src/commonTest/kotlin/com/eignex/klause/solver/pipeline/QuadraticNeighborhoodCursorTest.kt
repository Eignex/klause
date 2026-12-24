package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCompletion
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNeighborhoodAllowance
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNeighborhoodCursor
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class QuadraticNeighborhoodCursorTest {
    @Test
    fun `adaptive proposals and widening should survive cancelled sibling turns`() {
        val whole = mutableListOf<ExactNeighborhoodCondition>()
        val sliced = mutableListOf<ExactNeighborhoodCondition>()
        val wholeAllowance = QuadraticNeighborhoodAllowance(4, 100, null)
        val slicedAllowance = QuadraticNeighborhoodAllowance(4, 100, null)
        val completion = ExactNeighborhoodCompletion { _, _ -> ExactNeighborhoodResult.Refuted }
        val unpaused = QuadraticNeighborhoodCursor(
            2, true, 7, wholeAllowance, ExecutionControl.Never, { 0 },
            { released, radius, random ->
                ExactNeighborhoodCondition(
                    mapOf(0 to random.nextBoolean()),
                    mapOf(0 to if (0 in released) radius.negated() else BigFraction.ZERO),
                    mapOf(0 to radius),
                )
                    .also { whole += it }
            }, completion, { false },
        )
        val paused = QuadraticNeighborhoodCursor(
            2, true, 7, slicedAllowance, ExecutionControl.Never, { 0 },
            { released, radius, random ->
                ExactNeighborhoodCondition(
                    mapOf(0 to random.nextBoolean()),
                    mapOf(0 to if (0 in released) radius.negated() else BigFraction.ZERO),
                    mapOf(0 to radius),
                )
                    .also { sliced += it }
            }, completion, { false },
        )

        unpaused.use { assertTrue(it.advance(ExecutionControl.Never, Long.MAX_VALUE)) }
        paused.use {
            assertFalse(it.advance(ExecutionControl.Never, 1))
            assertFalse(it.advance(ExecutionControl { true }, 100))
            assertFalse(it.advance(ExecutionControl.Never, 1))
            assertTrue(it.advance(ExecutionControl.Never, 100))
        }

        assertEquals(whole, sliced)
        assertEquals(wholeAllowance.instructions, slicedAllowance.instructions)
    }

    @Test
    fun `reopening a neighborhood should not renew its containing move quota`() {
        val allowance = QuadraticNeighborhoodAllowance(2, 100, null)
        var queries = 0
        val completion = ExactNeighborhoodCompletion { _, _ ->
            queries++
            ExactNeighborhoodResult.Undecided
        }
        val condition = ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())
        val first = QuadraticNeighborhoodCursor(
            1, false, 1, allowance, ExecutionControl.Never, { 0 },
            { _, _, _ -> condition }, completion, { false },
        )
        first.use { assertFalse(it.advance(ExecutionControl.Never, 1)) }
        val reopened = QuadraticNeighborhoodCursor(
            1, false, 3, allowance, ExecutionControl.Never, { 0 },
            { _, _, _ -> condition }, completion, { false },
        )

        reopened.use {
            assertEquals(0L, it.work)
            assertTrue(it.advance(ExecutionControl.Never, 100))
            assertEquals(1L, it.work)
        }

        assertEquals(2, queries)
        assertEquals(2L, allowance.moves)
    }

    @Test
    fun `atomic repair work should charge the shared allowance once`() {
        val budget = NodeBudget(5)
        val allowance = QuadraticNeighborhoodAllowance(10, 100, budget.allowance)
        var nativeWork = 0L
        val completion = ExactNeighborhoodCompletion { _, _ ->
            nativeWork += 5
            ExactNeighborhoodResult.Undecided
        }
        val cursor = QuadraticNeighborhoodCursor(
            1, true, 1, allowance, ExecutionControl.Never, { nativeWork },
            { _, _, _ -> ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap()) }, completion, { false },
        )

        cursor.use { assertTrue(it.advance(ExecutionControl.Never, 1)) }

        assertEquals(1L, allowance.moves)
        assertEquals(5L, allowance.instructions)
        assertEquals(0L, budget.decisionsLeft())
    }

    @Test
    fun `closed neighborhood should reject another segment without spending work`() {
        val allowance = QuadraticNeighborhoodAllowance(10, 100, null)
        val cursor = QuadraticNeighborhoodCursor(
            1, true, 1, allowance, ExecutionControl.Never, { 0 },
            { _, _, _ -> error("closed cursor cannot propose") },
            ExactNeighborhoodCompletion { _, _ -> error("closed cursor cannot complete") }, { false },
        )

        cursor.close()
        cursor.close()

        assertFailsWith<IllegalStateException> { cursor.advance(ExecutionControl.Never, 1) }
        assertEquals(0L, allowance.instructions)
    }

    @Test
    fun `invocation cancellation should reach an atomic repair without the segment deadline`() {
        val allowance = QuadraticNeighborhoodAllowance(10, 100, null)
        var cancelled = false
        var reached = false
        val invocation = ExecutionControl { cancelled }
        val cursor = QuadraticNeighborhoodCursor(
            1, false, 1, allowance, ExecutionControl.Never, { 0 },
            { _, _, _ -> ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap()) },
            ExactNeighborhoodCompletion { _, stop ->
                assertFalse(stop())
                cancelled = true
                reached = stop()
                ExactNeighborhoodResult.Undecided
            },
            { false },
        )

        cursor.use { it.advance(ExecutionControl.Never, 100, invocation) }

        assertTrue(reached)
        assertEquals(1L, allowance.moves)
    }
}
