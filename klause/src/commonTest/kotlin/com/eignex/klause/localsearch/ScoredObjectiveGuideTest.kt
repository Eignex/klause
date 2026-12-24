package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.movesource.ObjectiveSeed
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.BatchObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.ScopedObjective
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class ScoredObjectiveGuideTest {
    @Test
    fun `strict descent should ignore an improvement only the batch score reports`() {
        val plateau = object : BatchObjective {
            override val batchLimit: Int = 8
            override fun evaluate(sample: Sample): Double = 1.0
            override fun evaluateBatch(samples: List<Sample>, scores: DoubleArray) = scores.fill(1.0 - 1e-14)
        }
        val state = guided(Problem(3, 0, emptyArray(), emptyArray()), plateau)

        assertNull(Cbls().pickMove(state))
    }

    @Test
    fun `candidates that break a constraint should not be scored`() {
        val scored = ArrayList<Sample>()
        val objective = Objective { sample ->
            scored.add(sample)
            0.0
        }
        val state = guided(
            Problem(2, 0, emptyArray(), arrayOf<Factor>(Clause(intArrayOf(Lit.make(0, true))))), objective, 0,
        )

        Cbls().pickMove(state)

        assertEquals(setOf(false, true), scored.map { it.boolValue(1) }.toSet())
        assertEquals(setOf(true), scored.map { it.boolValue(0) }.toSet())
    }

    @Test
    fun `cancellation should stop a scan before the next exact move change`() {
        var changes = 0
        val objective = object : IncrementalObjective {
            override fun evaluate(sample: Sample): Double = 0.0
            override fun deltaIfApplied(assignment: Assignment, move: Move): Double {
                changes++
                return 1.0
            }
        }
        val state = guided(Problem(4, 0, emptyArray(), emptyArray()), objective)

        val move = Cbls().pickMove(state, ExecutionControl { changes > 0 })

        assertNull(move)
        assertEquals(1, changes)
    }

    @Test
    fun `a scoped score should propose moves on its support alone`() {
        val objective = object : ScopedObjective {
            override val support: ObjectiveSupport = ObjectiveSupport(bools = intArrayOf(1), ints = intArrayOf(0))
            override fun evaluate(sample: Sample): Double = 0.0
        }
        val state = guided(Problem(2, 2, Array(2) { IntDomain(0, 3) }, emptyArray()), objective)
        val sink = MoveSink()

        ObjectiveSeed().generate(state, sink)

        assertEquals(
            setOf(Move.BoolFlip(1), Move.IntSet(0, 1), Move.IntSet(0, 2), Move.IntSet(0, 3)),
            sink.list.toSet(),
        )
    }

    @Test
    fun `a defined real in the support should stand for the inputs of its row`() {
        val open = Double.POSITIVE_INFINITY
        val problem = Problem(
            0, 1, arrayOf(IntDomain(0, 3)),
            arrayOf<Factor>(
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0),
                    LinearOp.EQ, 0.0),
            ),
            numRealVars = 3, realLower = doubleArrayOf(0.0, -open, 0.0), realUpper = doubleArrayOf(1.0, open, 1.0),
        )
        val objective = object : ScopedObjective {
            override val support: ObjectiveSupport = ObjectiveSupport(reals = intArrayOf(1))
            override fun evaluate(sample: Sample): Double = 0.0
        }

        val guide = assertNotNull(guided(problem, objective).scoredGuide)

        assertEquals(listOf(0), guide.intVars.toList())
        assertEquals(listOf(0), guide.realVars.toList())
    }

    @Test
    fun `an interrupted elimination should leave no held columns behind`() {
        val rows = Array<Factor>(30) { row ->
            Linear.real(
                intArrayOf(), doubleArrayOf(), IntArray(60) { it },
                DoubleArray(60) { 1.0 + (row * 7 + it * 13 + row * it) % 11 }, LinearOp.EQ, 0.0,
            )
        }
        val problem = tied(60, rows)
        var polls = 0
        val guide = assertNotNull(guided(problem, Objective { 0.0 }).scoredGuide)
        val fresh = assertNotNull(guided(problem, Objective { 0.0 }).scoredGuide)

        val interrupted = guide.heldReals(ExecutionControl(Cancellation { ++polls > 10 }))

        assertNull(interrupted)
        assertContentEquals(fresh.heldReals(ExecutionControl.Never), guide.heldReals(ExecutionControl.Never))
    }

    @Test
    fun `an interrupted check of the activators should be taken up again`() {
        val pairs = Array<Factor>(300) {
            Linear.real(
                intArrayOf(), doubleArrayOf(), intArrayOf(2 * it, 2 * it + 1), doubleArrayOf(1.0, 1.0),
                LinearOp.EQ, 0.0, reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true),
            )
        }
        val state = guided(tied(600, pairs, bools = 1), Objective { 0.0 })
        val guide = assertNotNull(state.scoredGuide)
        assertEquals(600, guide.heldReals(ExecutionControl.Never)?.size)
        state.apply(Move.BoolFlip(0))
        var polls = 0

        val interrupted = guide.heldReals(ExecutionControl(Cancellation { ++polls > 1 }))

        assertNull(interrupted)
        assertEquals(300, guide.heldReals(ExecutionControl.Never)?.size)
    }

    private fun tied(count: Int, rows: Array<Factor>, bools: Int = 0) = Problem(
        bools, 0, emptyArray(), rows, numRealVars = count,
        realLower = DoubleArray(count), realUpper = DoubleArray(count) { 1.0 },
    )

    private fun guided(problem: Problem, objective: Objective, vararg trueBools: Int): LocalSearchState {
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(1))
        for (b in trueBools) state.assignment.setBool(b, true)
        state.recompute()
        state.scoredGuide = ScoredObjectiveGuide(state, ObjectiveScorer(objective))
        state.shaping.objective = state.scoredGuide
        state.shaping.feasibilityGated = true
        return state
    }
}
