package com.eignex.klause.meta.alns

import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NeighborhoodAlnsTest {
    // Refutes every candidate and keeps the condition of each.
    private class RefutingRepair : NeighborhoodRepair {
        val conditions = ArrayList<NeighborhoodCondition>()

        override fun check(
            condition: NeighborhoodCondition,
            cancellation: ExecutionControl,
        ): NeighborhoodResult {
            conditions += condition
            return NeighborhoodResult.Refuted
        }
    }

    @Test
    fun `a progressing private pause should retain the remaining instruction grant`() {
        var work = 0L
        var checks = 0
        val search = NeighborhoodAlns(0, listOf(BigFraction.ZERO), NeighborhoodRepair { _, _ ->
            work++
            if (++checks == 1) NeighborhoodResult.Paused else NeighborhoodResult.Refuted
        }, coordinateValues = { emptyList() }, maximumMoves = 1, nativeWork = { work },
            continuePausedCompletion = { true })

        val done = search.advance(ExecutionControl.Never, 4)

        assertTrue(done)
        assertEquals(2, checks)
        assertTrue(search.work <= 4L)
    }

    @Test
    fun `a private pause without progress should yield the current grant`() {
        var checks = 0
        val search = NeighborhoodAlns(0, listOf(BigFraction.ZERO), NeighborhoodRepair { _, _ ->
            checks++
            NeighborhoodResult.Paused
        }, coordinateValues = { emptyList() }, maximumMoves = 1, continuePausedCompletion = { true })

        val done = search.advance(ExecutionControl.Never, 100)

        assertFalse(done)
        assertEquals(1, checks)
    }

    @Test
    fun `a stalled search should offer its best solution again`() {
        val best = Sample(booleanArrayOf(), longArrayOf(3))
        var found = false
        val search = NeighborhoodAlns(0, listOf(BigFraction.ZERO), NeighborhoodRepair { _, _ ->
            if (found) NeighborhoodResult.Refuted
            else NeighborhoodResult.Witness(best).also { found = true }
        }, objective = LinearObjective(intCoefficients = longArrayOf(1)),
            coordinateValues = { listOf(BigFraction.ofLong(3)) }, maximumMoves = 10)
        val offers = mutableListOf<Sample>()

        search.advance(ExecutionControl.Never, 100) { sample, _ -> offers += sample }

        assertTrue(offers.size > 1)
        assertTrue(offers.all { it === best })
    }

    @Test
    fun `cancellation should stop private resumption within the same grant`() {
        var work = 0L
        var checks = 0
        var cancelled = false
        val search = NeighborhoodAlns(0, listOf(BigFraction.ZERO), NeighborhoodRepair { _, _ ->
            work++
            checks++
            cancelled = true
            NeighborhoodResult.Paused
        }, coordinateValues = { emptyList() }, maximumMoves = 1, nativeWork = { work },
            continuePausedCompletion = { true })

        val done = search.advance(ExecutionControl { cancelled }, 100)

        assertFalse(done)
        assertEquals(1, checks)
    }

    @Test
    fun `a paused root operation should resume without spending a candidate allowance`() {
        var preparations = 0
        val repair = RefutingRepair()
        val search = NeighborhoodAlns(0, emptyList(), repair, coordinateValues = { emptyList() }, maximumMoves = 1,
            prepareBooleanCenter = { ++preparations > 1 }, centerPreparationPending = { preparations == 1 })

        assertFalse(search.advance(ExecutionControl.Never, 10))
        assertTrue(repair.conditions.isEmpty())
        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(2, preparations)
        assertEquals(1, repair.conditions.size)
    }

    @Test
    fun `completion exhaustion should stop retries after preparation spends its allowance`() {
        var exhausted = false
        var checks = 0
        val search = NeighborhoodAlns(0, listOf(BigFraction.ZERO), NeighborhoodRepair { _, _ ->
            checks++
            NeighborhoodResult.Undecided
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
        val conditions = ArrayList<NeighborhoodCondition>()
        var proposals = 0L
        val search = NeighborhoodAlns(0, listOf(BigFraction.ZERO), NeighborhoodRepair { condition, _ ->
            conditions += condition
            if (conditions.size == 1) NeighborhoodResult.Paused else NeighborhoodResult.Refuted
        }, coordinateValues = { emptyList() }, maximumMoves = 1,
            proposal = NeighborhoodProposal { _, _, _, _, _, _ ->
                val pins = mapOf(0 to BigFraction.ofLong(++proposals))
                NeighborhoodCondition(emptyMap(), pins, pins)
            })

        assertFalse(search.advance(ExecutionControl.Never, 10))
        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(conditions[0], conditions[1])
        assertEquals(1L, proposals)
    }

    @Test
    fun `root coordinate copying should resume after a completed oversized preparation`() {
        val repair = RefutingRepair()
        var nativeWork = 0L
        val search = NeighborhoodAlns(0, List(2) { BigFraction.ZERO }, repair,
            coordinateValues = { emptyList() }, maximumMoves = 1, nativeWork = { nativeWork },
            prepareBooleanCenter = {
                nativeWork += 10
                true
            },
            rootCoordinateValue = { BigFraction.ofLong(it + 3L) })

        assertFalse(search.advance(ExecutionControl.Never, 1))
        assertFalse(search.advance(ExecutionControl.Never, 1))
        assertTrue(repair.conditions.isEmpty())
        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(mapOf(0 to BigFraction.ofLong(3), 1 to BigFraction.ofLong(4)),
            repair.conditions.single().lower)
    }

    @Test
    fun `root copying should spend instructions only on guided coordinates`() {
        val repair = RefutingRepair()
        val search = NeighborhoodAlns(0, List(4) { BigFraction.ZERO }, repair,
            coordinateValues = { emptyList() }, maximumMoves = 1, prepareBooleanCenter = { true },
            rootCoordinateValue = { BigFraction.ONE }, rootCoordinateCount = 2)

        val done = search.advance(ExecutionControl.Never, 3)

        assertTrue(done)
        assertEquals(mapOf(0 to BigFraction.ONE, 1 to BigFraction.ONE, 2 to BigFraction.ZERO, 3 to BigFraction.ZERO),
            repair.conditions.single().lower)
    }

    @Test
    fun `root Boolean copying should resume without checking a partial center`() {
        val visited = ArrayList<Int>()
        val repair = RefutingRepair()
        val search = NeighborhoodAlns(
            3, emptyList(), repair, coordinateValues = { emptyList() }, maximumMoves = 1,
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
        assertTrue(repair.conditions.isEmpty())
        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(listOf(0, 1, 2), visited)
        assertEquals(mapOf(0 to true, 1 to false, 2 to false), repair.conditions.single().bools)
    }

    @Test
    fun `cancellation should withhold a partially copied Boolean center`() {
        var cancelled = false
        val repair = RefutingRepair()
        val search = NeighborhoodAlns(
            2, emptyList(), repair, coordinateValues = { emptyList() }, maximumMoves = 1,
            prepareBooleanCenter = { true },
            rootBooleanValue = {
                cancelled = true
                true
            },
        )

        assertFalse(search.advance(ExecutionControl { cancelled }, 10))

        assertEquals(0, repair.conditions.size)
    }

    @Test
    fun `Boolean center preparation should not exceed the instruction allowance`() {
        val repair = RefutingRepair()
        val search = NeighborhoodAlns(
            2, emptyList(), repair, coordinateValues = { emptyList() }, maximumInstructions = 1,
            prepareBooleanCenter = { true }, rootBooleanValue = { true },
        )

        assertTrue(search.advance(ExecutionControl.Never, 10))

        assertEquals(0, repair.conditions.size)
        assertEquals(1L, search.work)
        assertIs<SolveResult.Unknown>(search.solveResult(TerminationReason.BudgetExhausted))
    }

    @Test
    fun `a refuted neighborhood should not refute the source`() {
        val repair = RefutingRepair()
        val search = NeighborhoodAlns(
            0, listOf(BigFraction.ZERO), repair, coordinateValues = { emptyList() }, maximumMoves = 3,
        )

        search.advance(ExecutionControl.Never, 3)

        assertIs<SolveResult.Unknown>(search.solveResult(TerminationReason.BudgetExhausted))
        assertTrue(repair.conditions.isNotEmpty())
    }

    @Test
    fun `a zero move allowance should never invoke completion`() {
        val repair = RefutingRepair()
        val search = NeighborhoodAlns(
            0, emptyList(), repair, coordinateValues = { emptyList() }, nodeBudget = NodeBudget(0).allowance,
        )

        search.advance(ExecutionControl.Never, 10)

        assertEquals(0, repair.conditions.size)
    }

    @Test
    fun `failed coordinate repairs should widen retained search windows across slices`() {
        val repair = RefutingRepair()
        val search = NeighborhoodAlns(
            0, listOf(BigFraction.ZERO), repair, coordinateValues = { emptyList() }, maximumMoves = 8,
        )

        search.advance(ExecutionControl.Never, 3)
        search.advance(ExecutionControl.Never, 5)

        assertEquals(BigFraction.ZERO, repair.conditions.first().lower[0])
        assertTrue(repair.conditions.any { requireNotNull(it.upper[0]) > BigFraction.ONE })
    }

    @Test
    fun `heuristic optimization should keep exact improvements without optimum authority`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val cutoffs = ArrayList<BigFraction?>()
        var checks = 0L
        val search = NeighborhoodAlns(
            0,
            listOf(BigFraction.ZERO),
            NeighborhoodRepair { query, _ ->
                cutoffs += query.cutoff
                NeighborhoodResult.Witness(Sample(booleanArrayOf(), longArrayOf(10 - checks++)))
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

    @Test
    fun `adaptive proposals and widening should survive cancelled sibling turns`() {
        val whole = mutableListOf<NeighborhoodCondition>()
        val sliced = mutableListOf<NeighborhoodCondition>()
        val wholeAllowance = NeighborhoodAllowance(4, 100, null)
        val slicedAllowance = NeighborhoodAllowance(4, 100, null)
        val repair = NeighborhoodRepair { _, _ -> NeighborhoodResult.Refuted }

        fun recording(allowance: NeighborhoodAllowance, proposed: MutableList<NeighborhoodCondition>) =
            NeighborhoodAlns(
                boolCount = 0,
                centers = emptyList(),
                repair = repair,
                seed = 7,
                allowance = allowance,
                coordinateCount = 2,
                releaseProposal = { released, radius, random ->
                    NeighborhoodCondition(
                        mapOf(0 to random.nextBoolean()),
                        mapOf(0 to if (0 in released) radius.negated() else BigFraction.ZERO),
                        mapOf(0 to radius),
                    ).also { proposed += it }
                },
                acceptWitness = { false },
            )

        recording(wholeAllowance, whole).use { assertTrue(it.advance(ExecutionControl.Never, Long.MAX_VALUE)) }
        recording(slicedAllowance, sliced).use {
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
        val allowance = NeighborhoodAllowance(2, 100, null)
        var queries = 0
        val repair = NeighborhoodRepair { _, _ ->
            queries++
            NeighborhoodResult.Undecided
        }
        val condition = NeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())
        val first = NeighborhoodAlns(
            boolCount = 0,
            centers = emptyList(),
            repair = repair,
            seed = 1,
            allowance = allowance,
            coordinateCount = 1,
            releaseProposal = { _, _, _ -> condition },
            acceptWitness = { false },
        )
        first.use { assertFalse(it.advance(ExecutionControl.Never, 1)) }
        val reopened = NeighborhoodAlns(
            boolCount = 0,
            centers = emptyList(),
            repair = repair,
            seed = 3,
            allowance = allowance,
            coordinateCount = 1,
            releaseProposal = { _, _, _ -> condition },
            acceptWitness = { false },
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
        val allowance = NeighborhoodAllowance(10, 100, budget.allowance)
        var nativeWork = 0L
        val repair = NeighborhoodRepair { _, _ ->
            nativeWork += 5
            NeighborhoodResult.Undecided
        }
        val cursor = NeighborhoodAlns(
            boolCount = 0,
            centers = emptyList(),
            repair = repair,
            seed = 1,
            allowance = allowance,
            nativeWork = { nativeWork },
            coordinateCount = 1,
            releaseProposal = { _, _, _ -> NeighborhoodCondition(emptyMap(), emptyMap(), emptyMap()) },
            acceptWitness = { false },
        )

        cursor.use { assertTrue(it.advance(ExecutionControl.Never, 1)) }

        assertEquals(1L, allowance.moves)
        assertEquals(5L, allowance.instructions)
        assertEquals(0L, budget.decisionsLeft())
    }

    @Test
    fun `a paused repair should finish after it has spent the last of the allowance`() {
        var nativeWork = 0L
        var steps = 0
        val cursor = NeighborhoodAlns(
            boolCount = 0,
            centers = emptyList(),
            repair = NeighborhoodRepair { _, _ -> error("the repair runs within its work grant") },
            seed = 1,
            maximumInstructions = 5,
            nativeWork = { nativeWork },
            coordinateCount = 1,
            releaseProposal = { _, _, _ -> NeighborhoodCondition(emptyMap(), emptyMap(), emptyMap()) },
            acceptWitness = { false },
            repairWithinWork = { _, _, _ ->
                nativeWork += 100
                if (++steps < 3) NeighborhoodResult.Paused else NeighborhoodResult.Undecided
            },
            finishesStartedRepairs = true,
        )

        cursor.use {
            assertFalse(it.advance(ExecutionControl.Never, 1))
            assertFalse(it.advance(ExecutionControl.Never, 1))
            assertTrue(it.advance(ExecutionControl.Never, 1))
        }

        assertEquals(3, steps)
    }
}
