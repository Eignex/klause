package com.eignex.klause.factor.table

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class TableInvariantTest {
    @Test
    fun `sparse alias postings should fit a linear scoring allowance`() {
        val width = 128
        val tuples = LongArray(width * (width + 1)) { if (it / width == it % width) 1L else 2L }
        val table = Table(IntArray(width), tuples)
        val state = LocalSearchState(LocalSearchModel.open(intProblem(table, IntDomain(0, 2))), Random(0))
        state.assignAndRecompute(0)
        var polls = 0

        val delta = state.probe.scoringUnder(ExecutionControl { ++polls > 8 }) {
            state.netDelta(Move.IntSet(0, 1))
        }

        assertEquals(-1L, delta)
        assertEquals(width.toLong(), state.cost)
    }

    @Test
    fun `a probe across empty alias postings should respect cancellation`() {
        val table = Table(IntArray(1024), LongArray(1024) { 2L })
        val state = LocalSearchState(LocalSearchModel.open(intProblem(table, IntDomain(0, 2))), Random(0))
        state.assignAndRecompute(0)
        var polls = 0

        val delta = state.probe.scoringUnder(ExecutionControl { ++polls > 1 }) {
            state.netDelta(Move.IntSet(0, 1))
        }

        assertNull(delta)
    }

    @Test
    fun `a wide tuple seed should fit a linear scoring allowance`() {
        val width = 128
        val table = Table(IntArray(width) { it }, LongArray(width) { 1L })
        val problem = intProblem(table, *Array(width) { IntDomain(0, 1) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(*LongArray(width))
        var polls = 0

        val seeded = state.probe.scoringUnder(ExecutionControl { ++polls > 8 }) {
            state.factors[0].seedFeasible(state, 0)
        }

        assertEquals(true, seeded)
        assertTrue(table.xs.all { state.assignment.intValue(it) == 1L })
    }

    @Test
    fun `probing every column of a distant tuple should fit a linear scoring allowance`() {
        val width = 128
        val table = Table(IntArray(width) { it }, LongArray(width))
        val problem = intProblem(table, *Array(width) { IntDomain(0, 1) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(*LongArray(width) { 1L })
        val invariant = state.factors[0]
        var polls = 0

        val deltas = state.probe.scoringUnder(ExecutionControl { ++polls > 8 }) {
            table.xs.map { invariant.deltaIfIntSet(state, 0, it, 0L) }
        }

        assertEquals(List(width) { -1 }, deltas)
        assertEquals(width, invariant.violationDegree(state, 0))
    }

    @Test
    fun `an untouched row can become closest when an aliased edit loses two matches`() {
        val table = Table(intArrayOf(0, 1, 0, 2), longArrayOf(0, 1, 0, 1, 2, 1, 2, 0))
        val problem = intProblem(table, *Array(3) { IntDomain(0, 2) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 0, 0)

        val move = Move.IntSet(0, 1)
        val delta = state.netDelta(move)
        state.apply(move)

        assertEquals(1L, delta)
        assertEquals(3L, state.cost)
        assertEquals(-1L, state.netDelta(Move.IntSet(0, 0)))
    }

    @Test
    fun `a probe between dense and sparse supports should preserve the original distances`() {
        val tuples = LongArray(130 * 2) { cell ->
            val row = cell / 2
            if (cell % 2 == 1) row.toLong() else if (row == 129) 1L else 0L
        }
        val table = Table(intArrayOf(0, 1), tuples)
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 1), IntDomain(0, 129)), arrayOf<Factor>(table))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 129)

        val delta = state.factors[0].deltaIfIntSet(state, 0, 0, 1L)

        assertEquals(-1, delta)
        assertEquals(1, state.factors[0].violationDegree(state, 0))
    }

    @Test
    fun `indexed and interval scores should remain exact across repeated coordinates and compound probes`() {
        val xs = intArrayOf(0, 1, 0)
        val tuples = longArrayOf(0, 0, 0, 1, 2, 1, 2, 1, 2, 0, 2, 1, 1, 1, 1)
        for (intervals in listOf(false, true)) {
            val hi = if (intervals) longArrayOf(1, 0, 0, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2) else null
            val table = Table(xs, tuples, hi)
            val state = LocalSearchState(
                LocalSearchModel.open(Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf<Factor>(table))),
                Random(0),
            )
            state.assignAndRecompute(3, 3)
            fun degree(): Long = (0 until table.numTuples).minOf { row ->
                xs.indices.count { col ->
                    !tableCellContains(tuples, hi, xs.size, row, col, state.assignment.intValue(xs[col]))
                }
            }.toLong()

            val moves = listOf(
                Move.Compound(listOf(Move.IntSet(0, 1), Move.IntSet(1, 2))),
                Move.Compound(listOf(Move.IntSet(0, 1), Move.IntSet(1, 1))),
                Move.Compound(listOf(Move.IntSet(0, 0), Move.IntSet(1, 2))),
            )
            for (move in moves) {
                val before = state.assignment.snapshot()
                val cost = state.cost
                val predicted = state.netDelta(move)
                assertEquals(before, state.assignment.snapshot())
                assertEquals(cost, state.cost)
                for (part in move.parts) {
                    val primitive = part as Move.IntSet
                    val delta = state.netDelta(primitive)
                    val old = state.assignment.intValue(primitive.varId)
                    state.assignment.setInt(primitive.varId, primitive.newValue)
                    assertEquals(degree() - cost, delta)
                    state.assignment.setInt(primitive.varId, old)
                }
                state.apply(move)
                assertEquals(degree(), state.cost)
                assertEquals(state.cost - cost, predicted)
            }
        }
    }

    @Test
    fun `tuple moves should coordinate indicators and their channel product outputs`() {
        for (structured in listOf(false, true)) {
            for (bound in listOf(0, 1)) {
                val problem = intProblem(
                    arrayOf(
                        IntDomain(0, 1),
                        IntDomain(0, 1),
                        IntDomain(0, 1),
                        IntDomain(0, 1),
                        IntDomain(3, 3),
                        IntDomain(0, 3),
                    ),
                    Table(intArrayOf(0, 1, 2), longArrayOf(0, 0, 0, 1, 1, 1)),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(3), LinearOp.EQ, bound),
                    Product(3, 4, 5),
                    numBoolVars = 1,
                )
                val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
                state.invariants = assertNotNull(DefinitionalSweep.infer(problem.factors, 6)).network(6, 1)
                state.assignment.setBool(0, false)
                state.assignAndRecompute(0, 0, if (structured) 0L else 1L, 1L - bound, 3, 3L * (1L - bound))
                state.weights.factorWeights[0] = 3.0
                val cost = state.cost
                state.moveSink.proposer = 0

                if (structured) {
                    state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)
                } else {
                    state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
                }
                val move = state.moveSink.list.filterIsInstance<Move.Compound>().first {
                    Move.IntSet(0, 1) in it.parts && Move.IntSet(1, 1) in it.parts
                }
                val predicted = state.netDelta(move)
                val weighted = state.weightedNetDelta(move)
                state.apply(move)

                assertEquals(listOf(1L, 1L, 1L), (0..2).map(state.assignment::intValue))
                assertTrue(state.assignment.boolValue(0))
                assertEquals(bound.toLong(), state.assignment.intValue(3))
                assertEquals(3L * bound, state.assignment.intValue(5))
                assertEquals(state.cost - cost, predicted)
                assertEquals(3.0 * (state.cost - cost), weighted)
                assertEquals(0L, state.cost)
            }
        }
    }

    @Test
    fun `structured tuple moves should preserve protected coordinates atomically`() {
        for (protection in listOf("pin", "owner")) {
            val problem = intProblem(Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1)), *Array(2) { IntDomain(0, 1) })
            val assumptions = if (protection == "pin") Assumptions.None.withInt(0, 0) else Assumptions.None
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0), assumptions)
            state.assignAndRecompute(0, 0)
            if (protection == "owner") state.moveSink.setOwners(intArrayOf(7, -1))
            state.moveSink.proposer = 0

            state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

            assertTrue(state.moveSink.list.isEmpty())
            assertFalse(state.factors[0].isViolated(state, 0))
        }
    }

    @Test
    fun `an implicitly owned table should be able to enter an interval support`() {
        val problem = intProblem(
            Table(intArrayOf(0, 1), longArrayOf(3, 3, 0, 0), longArrayOf(3, 3, 2, 2)),
            *Array(2) { IntDomain(0, 3) },
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        state.seedImplicitFeasible()
        state.recompute()
        assertEquals(3L, state.assignment.intValue(0))
        assertEquals(3L, state.assignment.intValue(1))
        state.moveSink.proposer = 0

        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

        val move = state.moveSink.list.first()
        state.apply(move)
        assertTrue(state.assignment.intValue(0) in 0L..2L)
        assertTrue(state.assignment.intValue(1) in 0L..2L)
        assertFalse(state.factors[0].isViolated(state, 0))
    }

    @Test
    fun `a wildcard coordinate should remain searchable in an owned single row table`() {
        val problem = intProblem(
            Table(intArrayOf(0, 1), longArrayOf(3, Long.MIN_VALUE), longArrayOf(3, Long.MAX_VALUE)),
            *Array(2) { IntDomain(0, 3) },
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        state.seedImplicitFeasible()
        state.recompute()
        state.moveSink.proposer = 0

        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

        val move = state.moveSink.list.first()
        state.apply(move)
        assertEquals(3L, state.assignment.intValue(0))
        assertTrue(state.assignment.intValue(1) in 1L..3L)
        assertFalse(state.factors[0].isViolated(state, 0))
    }

    @Test
    fun `repeated coordinates should use a joint support value outside domain holes`() {
        for (reachable in listOf(true, false)) {
            var domain = IntDomain(0, 6).excludeValue(2).excludeValue(3)
            if (!reachable) domain = domain.excludeValue(4)
            val table = Table(intArrayOf(0, 0), longArrayOf(0, 2), longArrayOf(4, 4))
            val state = LocalSearchState(LocalSearchModel.open(intProblem(table, domain)), Random(0))
            state.assignment.setInt(0, 0)

            val seeded = state.factors[0].seedFeasible(state, 0)

            assertEquals(reachable, seeded)
            assertEquals(if (reachable) 4L else 0L, state.assignment.intValue(0))
        }
    }

    @Test
    fun `an unreachable pinned support should leave the seed assignment untouched`() {
        val problem = intProblem(
            Table(intArrayOf(0, 1), longArrayOf(0, 3), longArrayOf(1, 3)),
            *Array(2) { IntDomain(0, 3) },
        )
        val state = LocalSearchState(problem.bake(), Random(0), Assumptions(ints = mapOf(1 to 2L)))
        state.assignment.setInt(0, 2)
        state.assignment.setInt(1, 2)
        val before = state.assignment.snapshot()

        val seeded = state.factors[0].seedFeasible(state, 0)

        assertFalse(seeded)
        assertEquals(before, state.assignment.snapshot())
    }

    @Test
    fun `a table reading a defined integer should decline implicit seeding`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 9)),
            Product(0, 1, 2),
            Table(intArrayOf(0, 2), longArrayOf(1, 1, 0, 0), longArrayOf(1, 1, 3, 9)),
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        state.invariants = assertNotNull(DefinitionalSweep.infer(problem.factors, problem.numIntVars))
            .network(problem.numIntVars, problem.numBoolVars)

        val seeded = state.factors[1].seedFeasible(state, 1)

        assertFalse(seeded)
    }

    @Test
    fun `a wide table repair scan should charge work and stop before queueing every cell`() {
        val width = 4_096
        val table = Table(IntArray(width) { it }, LongArray(width) { 1L })
        val problem = intProblem(table, *Array(width) { IntDomain(0, 1) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(*LongArray(width))
        state.moveSink.proposer = 0
        var polls = 0
        var stoppedWork = 0L
        val stop = ExecutionControl(Cancellation { ++polls >= 2 }, WorkMeter { stoppedWork += it })

        val interrupted = state.probe.scoringUnder(stop) {
            state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        }

        assertNull(interrupted)
        assertTrue(state.moveSink.size < width)
        assertTrue(stoppedWork > 0L)

        state.moveSink.clear()
        state.moveSink.proposer = 0
        var fullWork = 0L
        val completed = state.probe.scoringUnder(ExecutionControl(accounting = WorkMeter { fullWork += it })) {
            state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        }

        assertNotNull(completed)
        assertTrue(state.moveSink.size >= width)
        assertTrue(fullWork > stoppedWork)
        assertTrue(fullWork >= width.toLong())
    }

    @Test
    fun `a sparse distance gap during table repair should honor cancellation`() {
        val width = 1_024
        val tuples = LongArray(2 * width) { index ->
            if (index < width) {
                if (index == 0) 1L else 0L
            } else {
                1L
            }
        }
        val table = Table(IntArray(width) { it }, tuples)
        val problem = intProblem(table, *Array(width) { IntDomain(0, 1) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(*LongArray(width))
        state.moveSink.proposer = 0
        var polls = 0

        val interrupted = state.probe.scoringUnder(ExecutionControl { ++polls >= 2 }) {
            state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        }

        assertNull(interrupted)
        assertEquals(0, state.moveSink.size)
    }

    @Test
    fun `stepped table initialization should yield bounded work before completing a large table`() {
        val size = 128
        val xs = IntArray(size) { it }
        val lower = LongArray(size * size) { if (it / size == it % size) 1L else 0L }
        val upper = LongArray(size * size) { 2L }
        for (interval in listOf(true, false)) {
            val table = Table(xs, lower, if (interval) upper else null)
            val problem = intProblem(table, *Array(size) { IntDomain(0, 2) })
            val model = LocalSearchModel.open(problem)
            val expected = LocalSearchState(model, Random(0))
            expected.assignAndRecompute(*LongArray(size))
            val state = LocalSearchState(model, Random(0))
            for (v in 0 until size) state.assignment.setInt(v, 0L)
            var stepWork = 0L
            val meter = WorkMeter { stepWork += it }
            val cursor = state.initializeFactorSteps(0, 1, meter).iterator()

            assertTrue(cursor.hasNext())
            cursor.next()
            val firstWork = stepWork
            assertTrue(firstWork in 1L until (size * size).toLong())
            assertTrue(cursor.hasNext())
            var steps = 1
            var maxStepWork = firstWork
            while (cursor.hasNext()) {
                stepWork = 0L
                cursor.next()
                steps++
                if (stepWork > maxStepWork) maxStepWork = stepWork
            }

            assertTrue(steps > 1)
            assertTrue(maxStepWork < (size * size).toLong())
            assertEquals(expected.cost, state.cost)
            assertEquals(expected.factorDegree[0], state.factorDegree[0])
            assertEquals(expected.netDelta(Move.IntSet(0, 1)), state.netDelta(Move.IntSet(0, 1)))
        }
    }

    @Test
    fun `sliced local search should pause mid table initialization on cancellation and resume cleanly`() {
        val size = 96
        val xs = IntArray(size) { it }
        val lower = LongArray(size * size) { if (it / size == it % size) 1L else 0L }
        val upper = LongArray(size * size) { 2L }
        val problem = intProblem(Table(xs, lower, upper), *Array(size) { IntDomain(0, 2) })
        val engine = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false)
        val params = LocalSearchParams(
            maxFlips = 1L,
            randomSeed = 0L,
            initialAssignment = Sample(booleanArrayOf(), LongArray(size) { 2L }),
        )
        engine.resumableSolve(params).use { handle ->
            repeat(2) {
                assertNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L))
                assertTrue(handle.preparationPending)
            }

            val result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

            assertIs<SolveResult.Sat>(result)
        }
    }
}
