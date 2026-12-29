package com.eignex.klause.solver.neighborhood

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class JointLinearRepairTest {
    private val joined = joinedColumns(LinearOp.EQ, integerUpper = 1, realLower = 0.5, realUpper = 1.0)
    private val integerCost = LinearObjective(intCoefficients = longArrayOf(1))
    private val joinedSource = joined.minimizedSource(integerCost)
    private val pinnedAtZero = pinned(0 to BigFraction.ZERO)

    private fun List<JointRepairComparison>.openedQueries(): Int =
        count { it.phase == "query" && it.disposition == "opened" }

    @Test
    fun `freeing both independent pin groups should complete an original source point`() {
        val model = disjointPairs(2, LinearOp.EQ, realLower = 0.5)
        val objective = LinearObjective(realCoefficients = DoubleArray(2) { 1.0 })
        val source = model.minimizedSource(objective)
        JointLinearRepair(model, source, objective, TheoryParams()).use { repair ->
            val result = repair.checkRepeatedly(unrestricted)

            val sample = assertIs<NeighborhoodResult.Witness>(result).sample

            assertEquals(listOf(1L, 1L), sample.ints.toList())
            source.assertWitness(sample)
        }
    }

    @Test
    fun `changed Boolean bounds and cutoff conditions should open their own query`() {
        val model = joinedColumns(LinearOp.EQ, integerUpper = 1, realLower = 0.5, realUpper = 1.0, numBoolVars = 1)
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val source = model.minimizedSource(objective)
        val condition = pinnedAtZero.copy(bools = mapOf(0 to false))
        val variants = listOf(condition.copy(bools = mapOf(0 to true)),
            condition.copy(lower = mapOf(0 to BigFraction.ONE)),
            condition.copy(upper = mapOf(0 to BigFraction.ONE)), condition.copy(cutoff = BigFraction.ONE))
        for (changed in variants) {
            val events = mutableListOf<JointRepairComparison>()
            JointLinearRepair(model, source, objective, TheoryParams(), onComparison = events::add).use { repair ->
                var result = repair.checkRepeatedly(condition)
                assertEquals(NeighborhoodResult.Refuted, result)

                result = repair.checkRepeatedly(changed)

                assertTrue(result != NeighborhoodResult.Paused)
                assertEquals(2, events.openedQueries())
            }
        }
    }

    @Test
    fun `mutating caller bounds should not turn a later feasible region into a remembered refutation`() {
        val pins = mutableMapOf(0 to BigFraction.ZERO)
        val condition = NeighborhoodCondition(emptyMap(), pins, pins)
        JointLinearRepair(joined, joinedSource, integerCost, TheoryParams()).use { repair ->
            var result = repair.checkRepeatedly(condition)
            assertEquals(NeighborhoodResult.Refuted, result)
            pins[0] = BigFraction.ONE

            result = repair.checkRepeatedly(condition)

            val point = assertIs<NeighborhoodResult.Witness>(result).sample
            assertEquals(1L, point.intValue(0))
            joinedSource.assertWitness(point)
        }
    }

    @Test
    fun `slice cancellation during reuse should pause before opening another query`() {
        val events = mutableListOf<JointRepairComparison>()
        JointLinearRepair(joined, joinedSource, integerCost, TheoryParams(), onComparison = events::add).use { repair ->
            val result = repair.checkRepeatedly(pinnedAtZero)
            assertEquals(NeighborhoodResult.Refuted, result)
            var polls = 0

            val cancelled = repair.check(pinnedAtZero, ExecutionControl { ++polls >= 3 })
            val resumed = repair.check(pinnedAtZero, ExecutionControl.Never)

            assertEquals(NeighborhoodResult.Paused, cancelled)
            assertEquals(NeighborhoodResult.Refuted, resumed)
            assertEquals(1, events.openedQueries())
        }
    }

    @Test
    fun `containing cancellation should withhold a remembered regional result`() {
        var cancelled = false
        val params = TheoryParams(cancellation = ExecutionControl { cancelled })
        JointLinearRepair(joined, joinedSource, integerCost, params).use { repair ->
            val result = repair.checkRepeatedly(pinnedAtZero)
            assertEquals(NeighborhoodResult.Refuted, result)
            cancelled = true

            val stopped = repair.attempt(pinnedAtZero, ExecutionControl.Never)

            assertEquals(NeighborhoodResult.Undecided, stopped.result)
            assertEquals(TerminationReason.Cancelled, stopped.reason)
        }
    }

    @Test
    fun `an attempt that saw an external point should not seed regional reuse`() {
        var offered: Sample? = Sample(BooleanArray(0), longArrayOf(1), doubleArrayOf(1.0),
            exactReals = listOf(BigFraction.ONE))
        val events = mutableListOf<JointRepairComparison>()
        JointLinearRepair(joined, joinedSource, integerCost, TheoryParams(),
            external = { offered }, onComparison = events::add).use { repair ->
            var result = repair.checkRepeatedly(pinnedAtZero)
            assertEquals(NeighborhoodResult.Refuted, result)
            offered = null

            result = repair.checkRepeatedly(pinnedAtZero)

            assertEquals(NeighborhoodResult.Refuted, result)
            assertEquals(2, events.openedQueries())
        }
    }
}
