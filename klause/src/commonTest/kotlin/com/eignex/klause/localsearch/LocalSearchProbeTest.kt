package com.eignex.klause.localsearch

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Element
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LocalSearchProbeTest {
    @Test
    fun `a stopped transitive reader scan should leave the next probe complete`() {
        val width = 512
        val state = LocalSearchState(LocalSearchModel.open(boolProblem(width + 2)), Random(3))
        state.invariants = InvariantNetwork(
            List(width + 1) { i ->
                val input = if (i == 0) 0 else 1
                DefinitionalSweep.SweepNode.BoolFold(i + 1, intArrayOf(Lit.make(input, true)), true)
            },
            0,
            width + 2,
        )
        state.recompute()
        val before = state.assignment.snapshot()
        val move = Move.BoolFlip(0)
        var visits = 0L
        val stop = ExecutionControl(Cancellation { visits >= width / 2 }, WorkMeter {
            assertEquals(false, state.assignment.boolValue(0))
            visits += it
        })

        val result = state.probe.scoringUnder(stop) { state.evaluateMove(move) }

        assertNull(result)
        assertEquals(before, state.assignment.snapshot())
        state.evaluateMove(move) { assertEquals(true, state.assignment.boolValue(width + 1)) }
        assertEquals(before, state.assignment.snapshot())
    }

    @Test
    fun `a cached definition cone should stop while saving coordinates`() {
        val width = 512
        val state = LocalSearchState(LocalSearchModel.open(boolProblem(width + 1)), Random(3))
        state.invariants = InvariantNetwork(
            List(width) { DefinitionalSweep.SweepNode.BoolFold(it + 1, intArrayOf(Lit.make(0, true)), true) },
            0,
            width + 1,
        )
        state.recompute()
        val move = Move.BoolFlip(0)
        state.evaluateMove(move)
        val before = state.assignment.snapshot()
        var visits = 0L
        val stop = ExecutionControl(Cancellation { visits > width }, WorkMeter {
            assertEquals(false, state.assignment.boolValue(0))
            visits += it
        })

        val result = state.probe.scoringUnder(stop) { state.evaluateMove(move) }

        assertNull(result)
        assertEquals(before, state.assignment.snapshot())
    }

    @Test
    fun `stopping a real reader scan should leave all outputs available on retry`() {
        val width = 64
        val problem = realProblem(
            *Array(width) { Product.real(0, 0, it + 1) },
            realLower = DoubleArray(width + 1),
            realUpper = DoubleArray(width + 1) { 4.0 },
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(1))
        state.realOperators = assertNotNull(RealOperatorDefinitions.detect(problem, state.realDefinitions))
        state.recompute()
        val before = state.assignment.snapshot()
        val move = Move.RealSet(0, 2.0)
        var visits = 0L
        val stop = ExecutionControl(Cancellation { visits >= width / 2 }, WorkMeter { visits += it })

        val result = state.probe.scoringUnder(stop) { state.evaluateMove(move) }

        assertNull(result)
        assertEquals(before, state.assignment.snapshot())
        state.evaluateMove(move) { assertEquals(4.0, state.assignment.realValue(width)) }
        assertEquals(before, state.assignment.snapshot())
    }

    @Test
    fun `small probes after a wide definition probe should preserve exact scores and assignment`() {
        val width = 2_048
        val smallCount = 2_048
        val numInts = 1 + width + smallCount
        val domains = Array(numInts) { IntDomain(0, 3) }
        val factors = Array<Factor>(width + smallCount) { index ->
            if (index < width) {
                Linear(intArrayOf(1), intArrayOf(1 + index), LinearOp.EQ, 1)
            } else {
                Linear(intArrayOf(1), intArrayOf(1 + index), LinearOp.EQ, 0)
            }
        }
        val problem = Problem(0, numInts, domains, factors)
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(7))
        state.invariants = InvariantNetwork(
            List(width) { index ->
                DefinitionalSweep.SweepNode.IntDef(
                    FunctionalObjective.Plus(
                        1 + index,
                        FunctionalObjective.Operand.v(0),
                        FunctionalObjective.Operand.c(1),
                    ),
                    intArrayOf(0),
                )
            },
            numInts,
            0,
        )
        for (i in 0 until width) state.assignment.setInt(1 + i, 1L)
        state.recompute()
        val objective = LinearObjective(intCoefficients = LongArray(numInts) { 1L })
        val snapshotBefore = state.assignment.snapshot()

        val wide = state.evaluateMove(Move.IntSet(0, 1L), objective)

        assertEquals(width.toLong(), wide.netDelta)
        assertEquals(width, wide.breakScore)
        assertEquals((width + 1).toDouble(), wide.objectiveDelta)
        assertEquals(0L, state.cost)

        val firstSmall = 1 + width
        for (i in 0 until smallCount) {
            val variable = firstSmall + i
            val single = state.evaluateMove(Move.IntSet(variable, 1L), objective)
            assertEquals(1L, single.netDelta)
            assertEquals(1, single.breakScore)
            assertEquals(1.0, single.objectiveDelta)

            val partner = firstSmall + (i + 1) % smallCount
            val distinctCompound = Move.Compound(listOf(Move.IntSet(variable, 1L), Move.IntSet(partner, 2L)))
            assertEquals(3.0, state.objectiveDelta(objective, distinctCompound))

            val duplicateCompound = Move.Compound(listOf(Move.IntSet(variable, 1L), Move.IntSet(variable, 2L)))
            assertEquals(2.0, state.objectiveDelta(objective, duplicateCompound))
        }

        assertEquals(0L, state.cost)
        assertEquals(snapshotBefore, state.assignment.snapshot())
    }

    @Test
    fun `probes and compound objective deltas should stay exact across generation wraparound`() {
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 2), IntDomain(0, 3), IntDomain(0, 2), IntDomain(0, 1),
                IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2),
            ),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.EQ, 2),
            Element(3, 6, longArrayOf(4, 5), true, 0),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = InvariantNetwork(
            listOf(
                DefinitionalSweep.SweepNode.IntDef(
                    FunctionalObjective.Plus(1, FunctionalObjective.Operand.v(0), FunctionalObjective.Operand.c(1)),
                    intArrayOf(0),
                ),
            ),
            7,
            0,
        )
        for ((variable, value) in longArrayOf(0, 1, 0, 0, 2, 0, 2).withIndex()) state.assignment.setInt(variable, value)
        state.recompute()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 10, 100, 0, 0, 1000, 0))

        // Stamp slots 0, 1, 2, and 5 at generation 1 before forcing wraparound.
        val initial = Move.Compound(listOf(Move.IntSet(0, 1L), Move.IntSet(2, 1L), Move.IntSet(5, 1L)))
        state.evaluateMove(initial, objective)
        val marks = assertNotNull(state.probe.slotMarks)
        marks.generation = Int.MAX_VALUE - 1

        // Advances to Int.MAX_VALUE while leaving stale generation-1 stamps on slots 2 and 5.
        val atMax = state.evaluateMove(Move.IntSet(0, 1L), objective)
        assertEquals(1L, atMax.netDelta)
        assertEquals(11.0, atMax.objectiveDelta)

        // Wraps generation to 1 inside compound linearObjectiveDelta; stale stamps must be cleared.
        val distinct = Move.Compound(listOf(Move.IntSet(2, 1L), Move.IntSet(5, 1L)))
        assertEquals(1100.0, state.objectiveDelta(objective, distinct))
        val duplicate = Move.Compound(listOf(Move.IntSet(2, 1L), Move.IntSet(2, 2L)))
        assertEquals(200.0, state.objectiveDelta(objective, duplicate))

        // Stamp cell 5 at generation 1, then wrap immediately before elementPreservingMove.
        marks.generation = Int.MAX_VALUE
        state.evaluateMove(Move.IntSet(5, 1L), objective)
        marks.generation = Int.MAX_VALUE
        val preserved = assertNotNull(state.elementPreservingMove(Move.IntSet(3, 1L), state.moveSink))
        assertEquals(Move.Compound(listOf(Move.IntSet(3, 1L), Move.IntSet(5, 2L))), preserved)

        // Stamp slots 0 and 1 at generation 1, then wrap immediately before probing them again.
        marks.generation = Int.MAX_VALUE
        state.evaluateMove(Move.IntSet(0, 1L), objective)
        marks.generation = Int.MAX_VALUE
        val afterWrap = state.evaluateMove(Move.IntSet(0, 1L), objective)
        assertEquals(1L, afterWrap.netDelta)
        assertEquals(11.0, afterWrap.objectiveDelta)
        assertEquals(0L, state.assignment.intValue(0))
        assertEquals(1L, state.assignment.intValue(1))
    }

    @Test
    fun `a cumulative repair probe should honor cancellation immediately after applying a move`() {
        val (state, move) = disjointSchedulesWithOutsideVars(scheduleCount = 512)
        val before = state.assignment.snapshot()
        var cancelled = false
        var pollsAfterCancel = 0
        val control = ExecutionControl(
            Cancellation {
                if (cancelled) pollsAfterCancel++
                cancelled
            },
        )

        val result = state.probe.scoringUnder(control) {
            state.evaluateMove(move, refineCumulative = true, capture = { cancelled = true })
        }

        assertNull(result)
        assertTrue(pollsAfterCancel > 0)
        assertEquals(before, state.assignment.snapshot())
    }

    @Test
    fun `a cumulative repair probe should not scale work with unrelated schedules`() {
        fun probeWork(scheduleCount: Int): Long {
            val (state, move) = disjointSchedulesWithOutsideVars(scheduleCount)
            val before = state.assignment.snapshot()
            var charged = 0L
            val result = state.probe.scoringUnder(ExecutionControl(accounting = WorkMeter { charged += it })) {
                state.evaluateMove(move, refineCumulative = true)
            }
            assertEquals(0.0, assertNotNull(result).cumulativeDelta)
            assertEquals(before, state.assignment.snapshot())
            return charged
        }

        assertEquals(probeWork(1), probeWork(512))
    }

    @Test
    fun `a cumulative repair probe touching many schedules should stop on cancellation and stay exact`() {
        val scheduleCount = 256
        val domains = Array(1 + scheduleCount) { IntDomain(0, 60) }
        val factors = Array<Factor>(scheduleCount) { i ->
            Cumulative(intArrayOf(0, i + 1), longArrayOf(50, 50), longArrayOf(2, 2), capacity = 2)
        }
        val state = LocalSearchState(LocalSearchModel.open(Problem(0, domains.size, domains, factors)), Random(5))
        state.violationSoftCap = 16
        state.recompute()
        state.weights.factorWeights.fill(1.5)
        val before = state.assignment.snapshot()
        val degreesBefore = state.factorDegree.copyOf()
        val payloadsBefore = state.intPayload.copyOf()
        val costBefore = state.cost
        val move = Move.Compound(listOf(Move.IntSet(0, 10L), Move.IntSet(1, 5L)))

        var fullCharged = 0L
        val full = assertNotNull(
            state.probe.scoringUnder(ExecutionControl(accounting = WorkMeter { fullCharged += it })) {
                state.evaluateMove(move, refineCumulative = true, weightedResidual = true)
            },
        )
        assertEquals(before, state.assignment.snapshot())

        var stoppedCharged = 0L
        val stop = ExecutionControl(Cancellation { stoppedCharged >= 32L }, WorkMeter { stoppedCharged += it })
        val interrupted = state.probe.scoringUnder(stop) {
            state.evaluateMove(move, refineCumulative = true, weightedResidual = true)
        }

        assertNull(interrupted)
        assertTrue(stoppedCharged < fullCharged)
        assertEquals(before, state.assignment.snapshot())
        assertContentEquals(degreesBefore, state.factorDegree)
        assertContentEquals(payloadsBefore, state.intPayload)
        assertEquals(costBefore, state.cost)

        val retry = state.evaluateMove(move, refineCumulative = true, weightedResidual = true)
        assertEquals(full.cumulativeDelta, retry.cumulativeDelta, 1e-9)
        assertEquals(full.weightedNetDelta, retry.weightedNetDelta, 1e-9)
        val expectedDelta = (0 until scheduleCount).sumOf { fid ->
            val beforeRaw = state.intPayload[fid]
            val afterRaw = if (fid == 0) 90 else 80
            val diff = cumulativeOverageFraction(afterRaw, state.violationSoftCap) -
                cumulativeOverageFraction(beforeRaw, state.violationSoftCap)
            1.5 * diff
        }
        assertEquals(expectedDelta, retry.cumulativeDelta, 1e-9)
        assertEquals(before, state.assignment.snapshot())
    }

    private fun disjointSchedulesWithOutsideVars(scheduleCount: Int): Pair<LocalSearchState, Move.Compound> {
        val outside0 = scheduleCount * 2
        val outside1 = outside0 + 1
        val domains = Array(outside1 + 1) { IntDomain(0, 4) }
        val factors = Array<Factor>(scheduleCount) { i ->
            Cumulative(intArrayOf(i * 2, i * 2 + 1), longArrayOf(2, 2), longArrayOf(1, 1), capacity = 1)
        }
        val state = LocalSearchState(LocalSearchModel.open(Problem(0, domains.size, domains, factors)), Random(7))
        state.recompute()
        val move = Move.Compound(listOf(Move.IntSet(outside0, 1L), Move.IntSet(outside1, 1L)))
        return state to move
    }
}
