package com.eignex.klause.localsearch

import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.schedule.Geometric
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.localsearch.strategy.ProbSat
import com.eignex.klause.localsearch.strategy.SimulatedAnnealing
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.BatchObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.ScopedObjective
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LocalSearchScoredObjectiveTest {
    @Test
    fun `minimize should reach the brute force optimum of a caller scored product`() {
        val problem = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 7) },
            arrayOf<Factor>(Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 11)),
        ).bake()
        val objective = Objective { s ->
            val gap = s.intValue(0) * s.intValue(1) - s.intValue(2) - 14
            (gap * gap + s.intValue(0)).toDouble()
        }
        val exhaustive = BruteForceSolver(problem).minimize(objective, BruteForceParams())
        val optimum = assertIs<MinimizeResult.Optimal>(exhaustive)

        val result = LocalSearchSolver(problem).minimize(objective, LocalSearchParams(maxFlips = 3_000, randomSeed = 1))

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(optimum.objective, best.objective)
        assertEquals(objective.evaluate(best.sample), best.objective)
    }

    @Test
    fun `minimize should descend a caller scored curve across a wide domain`() {
        val objective = Objective { s -> abs(s.intValue(0) - 61_803L).toDouble() }

        val result = LocalSearchSolver(line(100_000)).minimize(objective, fromZero(maxFlips = 60))

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `annealing should descend a caller scored curve`() {
        val objective = Objective { s -> abs(s.intValue(0) - 618L).toDouble() }
        val solver = LocalSearchSolver(line(1_000), SimulatedAnnealing.optimizer(Geometric(1.0, 0.99, 0.01)))

        val result = solver.minimize(objective, fromZero(maxFlips = 400))

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `batch scores should guide the walk without reaching a result`() {
        val batches = ArrayList<Int>()
        val objective = object : BatchObjective {
            override val batchLimit: Int = 3
            override fun evaluate(sample: Sample): Double = abs(sample.intValue(0) - 618L) / 7.0
            override fun evaluateBatch(samples: List<Sample>, scores: DoubleArray) {
                batches.add(samples.size)
                for (i in samples.indices) scores[i] = evaluate(samples[i]) - 1e-13 * (i + 1)
            }
        }

        val incumbents = LocalSearchSolver(line(1_000)).improvements(objective, fromZero(maxFlips = 60))
            .filterIsInstance<MinimizeResult.WithSample>().toList()

        assertEquals(0.0, incumbents.last().objectiveValue)
        for (r in incumbents) assertEquals(objective.evaluate(r.sample), r.objectiveValue)
        assertTrue(batches.isNotEmpty() && batches.all { it in 1..3 }, "batches $batches")
    }

    @Test
    fun `exact move changes should replace scoring the neighbours`() {
        var scored = 0
        val objective = object : IncrementalObjective {
            override fun evaluate(sample: Sample): Double {
                scored++
                return value(sample.intValue(0))
            }
            override fun deltaIfApplied(assignment: Assignment, move: Move): Double =
                value(assertIs<Move.IntSet>(move).newValue) - value(assignment.intValue(0))
            private fun value(x: Long): Double = abs(x - 618L).toDouble()
        }

        val result = LocalSearchSolver(line(1_000)).minimize(objective, fromZero(maxFlips = 20))

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
        assertTrue(scored <= 40, "scored $scored points")
    }

    @Test
    fun `a rejected optimum should give way to the runner up beside it`() {
        val objective = rejecting(500) { abs(it - 500L).toDouble() }
        val exchange = IncumbentExchange.minimizing<Sample>()

        val incumbents = LocalSearchSolver(line(1_000))
            .improvements(objective, fromZero(maxFlips = 20).copy(pooledIncumbents = exchange))
            .filterIsInstance<MinimizeResult.WithSample>().toList()

        assertEquals(1.0, incumbents.last().objectiveValue)
        assertTrue(incumbents.none { it.sample.intValue(0) == 500L })
        assertEquals(1.0, assertNotNull(exchange.current()).objective)
    }

    @Test
    fun `a non finite score should guide the walk without being reported`() {
        val objective = Objective { s ->
            val x = s.intValue(0)
            if (x == 0L) Double.NEGATIVE_INFINITY else abs(x - 500L).toDouble()
        }

        val incumbents = LocalSearchSolver(line(1_000)).improvements(objective, fromZero(maxFlips = 20))
            .filterIsInstance<MinimizeResult.WithSample>().toList()

        assertEquals(0.0, incumbents.last().objectiveValue)
        assertTrue(incumbents.all { it.objectiveValue.isFinite() })
    }

    @Test
    fun `a model whose feasible points are all rejected should end unknown`() {
        val objective = object : SelectiveObjective {
            override fun evaluate(sample: Sample): Double = sample.intValue(0).toDouble()
            override fun admits(sample: Sample): Boolean = false
        }

        val result = LocalSearchSolver(line(10)).minimize(objective, fromZero(maxFlips = 50))

        assertIs<MinimizeResult.Unknown>(result)
    }

    @Test
    fun `a scoped score should descend through the inputs of a maintained output`() {
        val problem = Problem(
            0,
            3,
            arrayOf(IntDomain(0, 1_000), IntDomain(2, 2), IntDomain(0, 2_000)),
            arrayOf<Factor>(Product(a = 0, b = 1, result = 2)),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem))
        val objective = object : ScopedObjective {
            override val support: ObjectiveSupport = ObjectiveSupport(ints = intArrayOf(2))
            override fun evaluate(sample: Sample): Double = abs(sample.intValue(2) - 1_236L).toDouble()
        }
        val solver = LocalSearchSolver(problem.bake(), definitionalSweep = sweep, perMoveInvariants = true)
        val start = Sample(BooleanArray(0), longArrayOf(0, 2, 0))

        val result = solver.minimize(
            objective, LocalSearchParams(maxFlips = 60, randomSeed = 1, initialAssignment = start),
        )

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `a resumed scored walk should match an uninterrupted one`() {
        val objective = Objective { s -> abs(s.intValue(0) - 618L).toDouble() }
        val solver = LocalSearchSolver(line(1_000))
        val params = fromZero(maxFlips = 60)
        val expected = assertIs<MinimizeResult.BestFound>(solver.minimize(objective, params))

        val actual = solver.resumable(objective, params).use { handle ->
            var result: MinimizeResult? = null
            repeat(100) { if (result == null) result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) {} }
            assertIs<MinimizeResult.BestFound>(result)
        }

        assertEquals(expected.sample, actual.sample)
        assertEquals(expected.objective, actual.objective)
    }

    @Test
    fun `a linear objective passed as a score should follow the linear walk`() {
        val linear = LinearObjective(intCoefficients = longArrayOf(1, -2, 1))
        val problem = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 9) },
            arrayOf<Factor>(Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.EQ, 12)),
        ).bake()
        val params = LocalSearchParams(maxFlips = 200, randomSeed = 5)
        val expected = LocalSearchSolver(problem).improvements(linear, params)
            .filterIsInstance<MinimizeResult.WithSample>().map { it.sample }.toList()

        val scored: Objective = linear
        val actual = LocalSearchSolver(problem).openImprovements(scored, params).use { stream ->
            stream.filterIsInstance<MinimizeResult.WithSample>().map { it.sample }.toList()
        }

        assertEquals(expected, actual)
    }

    @Test
    fun `a violation native descent should reject an objective it cannot ratchet`() {
        val objective = Objective { s -> s.intValue(0).toDouble() }
        val params = fromZero(maxFlips = 20)

        assertFailsWith<IllegalArgumentException> {
            LocalSearchSolver(line(10), ProbSat()).minimize(objective, params)
        }
        val mixed = LocalSearchSolver(line(10), ProbSat(), optimizeStrategy = Cbls()).minimize(objective, params)
        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(mixed).objective)
    }

    private fun line(max: Long) = Problem(0, 1, arrayOf(IntDomain(0, max)), emptyArray()).bake()

    private fun fromZero(maxFlips: Long) = LocalSearchParams(
        maxFlips = maxFlips,
        randomSeed = 1,
        initialAssignment = Sample(BooleanArray(0), longArrayOf(0)),
    )

    private fun rejecting(refused: Long, score: (Long) -> Double) = object : SelectiveObjective {
        override fun evaluate(sample: Sample): Double = score(sample.intValue(0))
        override fun admits(sample: Sample): Boolean = sample.intValue(0) != refused
    }
}
