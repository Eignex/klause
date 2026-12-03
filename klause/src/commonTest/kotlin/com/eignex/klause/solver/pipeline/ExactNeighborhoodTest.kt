package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.portfolio.PortfolioLifecycleKind
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ExactNeighborhoodTest {
    @Test
    fun `a checked center should reach a query while local center preparation remains paused`() {
        var preparations = 0
        var shared: VerifiedIncumbent<Sample, BigFraction>? = null
        val observations = mutableListOf<PortfolioLifecycleKind>()
        val six = BigFraction.ofLong(6)
        val search = ExactNeighborhood(
            0, listOf(BigFraction.ZERO), ExactNeighborhoodCompletion { _, _ -> error("expected the checked center") },
            objective = LinearObjective(intCoefficients = longArrayOf(1)), coordinateValues = { emptyList() },
            maximumMoves = 1,
            prepareBooleanCenter = {
                preparations++
                false
            },
            centerPreparationPending = { true },
            sharedIncumbents = ExactNeighborhoodIncumbents(
                current = { shared },
                coordinate = { sample, index -> BigFraction.ofLong(sample.intValue(index)) },
                check = { condition, _, onConditioned ->
                    assertEquals(six, condition.cutoff)
                    assertEquals(BigFraction.ofLong(5), condition.lower[0])
                    onConditioned()
                    ExactNeighborhoodResult.Refuted
                },
                observe = { kind, _ -> observations += kind },
            ),
        )
        assertFalse(search.advance(ExecutionControl.Never, 10))
        shared = VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(6)), six, 1)

        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(1, preparations)
        assertEquals(listOf(PortfolioLifecycleKind.INCUMBENT_READ, PortfolioLifecycleKind.INCUMBENT_IMPORTED,
            PortfolioLifecycleKind.INCUMBENT_CONSUMED), observations)
    }

    @Test
    fun `a borrowed cutoff should keep the worker witness and its own objective`() {
        val local = Sample(BooleanArray(0), longArrayOf(8))
        val borrowed = Sample(BooleanArray(0), longArrayOf(6))
        var shared: VerifiedIncumbent<Sample, BigFraction>? = null
        val search = ExactNeighborhood(
            0, listOf(BigFraction.ZERO), ExactNeighborhoodCompletion { _, _ ->
                ExactNeighborhoodResult.Witness(local)
            },
            objective = LinearObjective(intCoefficients = longArrayOf(1)),
            coordinateValues = { listOf(BigFraction.ofLong(it.intValue(0))) },
            maximumMoves = 2,
            sharedIncumbents = ExactNeighborhoodIncumbents(
                current = { shared },
                coordinate = { sample, index -> BigFraction.ofLong(sample.intValue(index)) },
                check = { _, _, onConditioned ->
                    onConditioned()
                    ExactNeighborhoodResult.Refuted
                },
                observe = { _, _ -> },
            ),
        )
        search.advance(ExecutionControl.Never, 1)
        shared = VerifiedIncumbent(borrowed, BigFraction.ofLong(6), 1)

        search.advance(ExecutionControl.Never, 3)

        val result = assertIs<MinimizeResult.BestFound>(search.minimizeResult(TerminationReason.BudgetExhausted))
        assertEquals(8L, result.sample.intValue(0))
        assertEquals(8.0, result.objective)
    }

    @Test
    fun `a progressing private pause should retain the remaining instruction grant`() {
        var work = 0L
        var checks = 0
        val search = ExactNeighborhood(0, listOf(BigFraction.ZERO), ExactNeighborhoodCompletion { _, _ ->
            work++
            if (++checks == 1) ExactNeighborhoodResult.Paused else ExactNeighborhoodResult.Refuted
        }, coordinateValues = { emptyList() }, maximumMoves = 1, nativeWork = { work },
            continuePausedCompletion = { true })

        val done = search.advance(ExecutionControl.Never, 4)

        assertTrue(done)
        assertEquals(2, checks)
        assertEquals(4L, search.work)
        assertEquals(1.0, search.stats.ls.completionsRefuted.sum)
    }

    @Test
    fun `a private pause without progress should yield the current grant`() {
        var checks = 0
        val search = ExactNeighborhood(0, listOf(BigFraction.ZERO), ExactNeighborhoodCompletion { _, _ ->
            checks++
            ExactNeighborhoodResult.Paused
        }, coordinateValues = { emptyList() }, maximumMoves = 1, continuePausedCompletion = { true })

        val done = search.advance(ExecutionControl.Never, 100)

        assertFalse(done)
        assertEquals(1, checks)
        assertEquals(1L, search.work)
    }

    @Test
    fun `cancellation should stop private resumption within the same grant`() {
        var work = 0L
        var checks = 0
        var cancelled = false
        val search = ExactNeighborhood(0, listOf(BigFraction.ZERO), ExactNeighborhoodCompletion { _, _ ->
            work++
            checks++
            cancelled = true
            ExactNeighborhoodResult.Paused
        }, coordinateValues = { emptyList() }, maximumMoves = 1, nativeWork = { work },
            continuePausedCompletion = { true })

        val done = search.advance(ExecutionControl { cancelled }, 100)

        assertFalse(done)
        assertEquals(1, checks)
        assertEquals(2L, search.work)
    }

    @Test
    fun `a paused root operation should resume without spending a candidate allowance`() {
        var preparations = 0
        var checks = 0
        val search = ExactNeighborhood(0, emptyList(), ExactNeighborhoodCompletion { _, _ ->
            checks++
            ExactNeighborhoodResult.Refuted
        }, coordinateValues = { emptyList() }, maximumMoves = 1,
            prepareBooleanCenter = { ++preparations > 1 }, centerPreparationPending = { preparations == 1 })

        assertFalse(search.advance(ExecutionControl.Never, 10))
        assertEquals(0.0, search.stats.ls.completions.sum)
        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(2, preparations)
        assertEquals(1, checks)
    }

    @Test
    fun `completion exhaustion should stop retries after preparation spends its allowance`() {
        var exhausted = false
        var checks = 0
        val search = ExactNeighborhood(0, listOf(BigFraction.ZERO), ExactNeighborhoodCompletion { _, _ ->
            checks++
            ExactNeighborhoodResult.Undecided
        }, coordinateValues = { emptyList() }, prepareBooleanCenter = {
            exhausted = true
            false
        }, completionExhausted = { exhausted })

        assertTrue(search.advance(ExecutionControl.Never, Long.MAX_VALUE))

        assertEquals(0, checks)
        assertIs<SolveResult.Unknown>(search.solveResult(TerminationReason.BudgetExhausted))
    }

    @Test
    fun `a paused completion should resume the same candidate before drawing another move`() {
        val conditions = ArrayList<ExactNeighborhoodCondition>()
        var proposals = 0L
        val search = ExactNeighborhood(0, listOf(BigFraction.ZERO), ExactNeighborhoodCompletion { condition, _ ->
            conditions += condition
            if (conditions.size == 1) ExactNeighborhoodResult.Paused else ExactNeighborhoodResult.Refuted
        }, coordinateValues = { emptyList() }, maximumMoves = 1,
            proposal = ExactNeighborhoodProposal { _, _, _, _, _, _ ->
                val pins = mapOf(0 to BigFraction.ofLong(++proposals))
                ExactNeighborhoodCondition(emptyMap(), pins, pins)
            })

        assertFalse(search.advance(ExecutionControl.Never, 10))
        assertEquals(0.0, search.stats.ls.completions.sum)
        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(conditions[0], conditions[1])
        assertEquals(1L, proposals)
        assertEquals(1.0, search.stats.ls.completionsRefuted.sum)
        assertEquals(2L, search.work)
    }

    @Test
    fun `root coordinate copying should resume after a completed oversized preparation`() {
        val conditions = ArrayList<ExactNeighborhoodCondition>()
        var nativeWork = 0L
        val search = ExactNeighborhood(0, List(2) { BigFraction.ZERO }, ExactNeighborhoodCompletion { condition, _ ->
            conditions += condition
            ExactNeighborhoodResult.Refuted
        }, coordinateValues = { emptyList() }, maximumMoves = 1, nativeWork = { nativeWork },
            prepareBooleanCenter = {
                nativeWork += 10
                true
            },
            rootCoordinateValue = { BigFraction.ofLong(it + 3L) })

        assertFalse(search.advance(ExecutionControl.Never, 1))
        assertFalse(search.advance(ExecutionControl.Never, 1))
        assertTrue(conditions.isEmpty())
        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(mapOf(0 to BigFraction.ofLong(3), 1 to BigFraction.ofLong(4)), conditions.single().lower)
        assertEquals(11L, search.work)
    }

    @Test
    fun `root copying should spend instructions only on guided coordinates`() {
        val conditions = ArrayList<ExactNeighborhoodCondition>()
        val search = ExactNeighborhood(0, List(4) { BigFraction.ZERO }, ExactNeighborhoodCompletion { condition, _ ->
            conditions += condition
            ExactNeighborhoodResult.Refuted
        }, coordinateValues = { emptyList() }, maximumMoves = 1, prepareBooleanCenter = { true },
            rootCoordinateValue = { BigFraction.ONE }, rootCoordinateCount = 2)

        val done = search.advance(ExecutionControl.Never, 3)

        assertTrue(done)
        assertEquals(mapOf(0 to BigFraction.ONE, 1 to BigFraction.ONE, 2 to BigFraction.ZERO, 3 to BigFraction.ZERO),
            conditions.single().lower)
        assertEquals(3L, search.work)
    }

    @Test
    fun `root Boolean copying should resume without checking a partial center`() {
        val visited = ArrayList<Int>()
        val conditions = ArrayList<ExactNeighborhoodCondition>()
        val search = ExactNeighborhood(
            3,
            emptyList(),
            ExactNeighborhoodCompletion { condition, _ ->
                conditions += condition
                ExactNeighborhoodResult.Refuted
            },
            coordinateValues = { emptyList() },
            maximumMoves = 1,
            prepareBooleanCenter = { true },
            rootBooleanValue = { variable ->
                visited += variable
                when (variable) {
                    0 -> true
                    1 -> false
                    else -> null
                }
            },
        )

        assertFalse(search.advance(ExecutionControl.Never, 1))
        assertTrue(conditions.isEmpty())
        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(listOf(0, 1, 2), visited)
        assertEquals(mapOf(0 to true, 1 to false, 2 to false), conditions.single().bools)
        assertEquals(4L, search.work)
    }

    @Test
    fun `cancellation should withhold a partially copied Boolean center`() {
        var cancelled = false
        var checks = 0
        val search = ExactNeighborhood(
            2,
            emptyList(),
            ExactNeighborhoodCompletion { _, _ ->
                checks++
                ExactNeighborhoodResult.Refuted
            },
            coordinateValues = { emptyList() },
            maximumMoves = 1,
            prepareBooleanCenter = { true },
            rootBooleanValue = {
                cancelled = true
                true
            },
        )

        assertFalse(search.advance(ExecutionControl { cancelled }, 10))

        assertEquals(0, checks)
        assertEquals(1L, search.work)
        assertEquals(0.0, search.stats.ls.completions.sum)
    }

    @Test
    fun `Boolean center preparation should not exceed the instruction allowance`() {
        var checks = 0
        val search = ExactNeighborhood(
            2,
            emptyList(),
            ExactNeighborhoodCompletion { _, _ ->
                checks++
                ExactNeighborhoodResult.Refuted
            },
            coordinateValues = { emptyList() },
            maximumInstructions = 1,
            prepareBooleanCenter = { true },
            rootBooleanValue = { true },
        )

        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(0, checks)
        assertEquals(1L, search.work)
        assertIs<SolveResult.Unknown>(search.solveResult(TerminationReason.BudgetExhausted))
    }

    @Test
    fun `declined root preparation should keep incomplete move accounting`() {
        var checks = 0
        val search = ExactNeighborhood(
            1,
            emptyList(),
            ExactNeighborhoodCompletion { _, _ ->
                checks++
                ExactNeighborhoodResult.Refuted
            },
            coordinateValues = { emptyList() },
            maximumMoves = 1,
            prepareBooleanCenter = { false },
        )

        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(0, checks)
        assertEquals(1.0, search.stats.ls.completionsUndecided.sum)
        assertIs<SolveResult.Unknown>(search.solveResult(TerminationReason.BudgetExhausted))
    }

    @Test
    fun `a refuted neighborhood should not refute the source`() {
        val search = ExactNeighborhood(
            0,
            listOf(BigFraction.ZERO),
            ExactNeighborhoodCompletion { _, _ -> ExactNeighborhoodResult.Refuted },
            coordinateValues = { emptyList() },
            maximumMoves = 3,
        )

        search.advance(ExecutionControl.Never, 3)

        assertIs<SolveResult.Unknown>(search.solveResult(TerminationReason.BudgetExhausted))
        assertEquals(3.0, search.stats.ls.completionsRefuted.sum)
    }

    @Test
    fun `a zero move allowance should never invoke completion`() {
        var checks = 0
        val search = ExactNeighborhood(
            0,
            emptyList(),
            ExactNeighborhoodCompletion { _, _ ->
                checks++
                ExactNeighborhoodResult.Refuted
            },
            coordinateValues = { emptyList() },
            nodeBudget = NodeBudget(0).allowance,
        )

        search.advance(ExecutionControl.Never, 10)

        assertEquals(0, checks)
        assertEquals(0.0, search.stats.ls.moves.sum)
    }

    @Test
    fun `failed coordinate repairs should widen retained search windows across slices`() {
        val windows = ArrayList<ExactNeighborhoodCondition>()
        val search = ExactNeighborhood(
            0,
            listOf(BigFraction.ZERO),
            ExactNeighborhoodCompletion { query, _ ->
                windows += query
                ExactNeighborhoodResult.Refuted
            },
            coordinateValues = { emptyList() },
            maximumMoves = 8,
        )

        search.advance(ExecutionControl.Never, 3)
        search.advance(ExecutionControl.Never, 5)

        assertEquals(BigFraction.ZERO, windows.first().lower[0])
        assertTrue(windows.any { requireNotNull(it.upper[0]) > BigFraction.ONE })
        assertEquals(8.0, search.stats.ls.moves.sum)
    }

    @Test
    fun `heuristic optimization should keep exact improvements without optimum authority`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val cutoffs = ArrayList<BigFraction?>()
        var checks = 0L
        val search = ExactNeighborhood(
            0,
            listOf(BigFraction.ZERO),
            ExactNeighborhoodCompletion { query, _ ->
                cutoffs += query.cutoff
                ExactNeighborhoodResult.Witness(Sample(booleanArrayOf(), longArrayOf(10 - checks++)))
            },
            objective,
            coordinateValues = { listOf(BigFraction.ofLong(it.intValue(0))) },
            maximumMoves = 3,
        )

        search.advance(ExecutionControl.Never, 3)

        assertEquals(listOf(null, BigFraction.ofLong(10), BigFraction.ofLong(9)), cutoffs)
        assertEquals(
            8.0,
            assertIs<MinimizeResult.BestFound>(
                search.minimizeResult(TerminationReason.BudgetExhausted),
            ).objective,
        )
    }
}
