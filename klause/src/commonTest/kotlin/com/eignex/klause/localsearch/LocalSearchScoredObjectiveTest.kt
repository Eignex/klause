package com.eignex.klause.localsearch

import com.eignex.klause.backtrack.tolerantReals
import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.MoveSource
import com.eignex.klause.localsearch.movesource.MoveSourceId
import com.eignex.klause.localsearch.movesource.Phase
import com.eignex.klause.localsearch.movesource.Pool
import com.eignex.klause.localsearch.schedule.Geometric
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.ProbSat
import com.eignex.klause.localsearch.strategy.SimulatedAnnealing
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.BatchObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.ScopedObjective
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.objective.WideScore
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.verifyRealCoordinates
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
    fun `the walk should keep the exactly better of two points that tie in binary64`() {
        val objective = WideScore { abs(it.intValue(0) - 5L) }
        val solver = LocalSearchSolver(line(10), SimulatedAnnealing.optimizer(Geometric(1.0, 0.99, 0.01)))

        val result = solver.minimize(objective, fromZero(maxFlips = 200))

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(5L, best.sample.intValue(0))
        assertEquals(objective.exact(0L), best.exactObjective)
    }

    @Test
    fun `a guide that disagrees with the exact score should not decide the incumbent`() {
        val objective = object : WideScore(tail = { 10L - it.intValue(0) }) {
            override fun evaluate(sample: Sample): Double = sample.intValue(0).toDouble()
        }

        val incumbents = LocalSearchSolver(line(10)).improvements(objective, fromZero(maxFlips = 60))
            .filterIsInstance<MinimizeResult.BestFound>().toList()

        val scores = incumbents.map { checkNotNull(it.exactObjective) }
        assertEquals(incumbents.map { objective.evaluateExact(it.sample) }, scores)
        assertTrue(scores.zipWithNext().all { (standing, next) -> next <= standing }, "$scores")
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
    fun `a violation native descent should reject an objective it cannot ratchet`() {
        val objective = Objective { s -> s.intValue(0).toDouble() }
        val params = fromZero(maxFlips = 20)

        assertFailsWith<IllegalArgumentException> {
            LocalSearchSolver(line(10), ProbSat()).minimize(objective, params)
        }
        val mixed = LocalSearchSolver(line(10), ProbSat(), optimizeStrategy = Cbls()).minimize(objective, params)
        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(mixed).objective)
    }

    @Test
    fun `only a caller score should be completed without a configured completion`() {
        val solver = LocalSearchSolver(coupled())
        val params = LocalSearchParams(maxFlips = 200, randomSeed = 1)
        val linear = LinearObjective(realCoefficients = doubleArrayOf(1.0))

        val solved = solver.solve(params)
        val descended = solver.minimize(linear, params)
        val scored = solver.minimize(Objective { it.approximateRealValue(0) }, params)

        assertEquals(TerminationReason.Unsupported, assertIs<SolveResult.Unknown>(solved).reason)
        assertEquals(TerminationReason.Unsupported, assertIs<MinimizeResult.Unknown>(descended).reason)
        assertIs<MinimizeResult.BestFound>(scored)
    }

    @Test
    fun `each incumbent over real columns should be a solution valued by its own score`() {
        val problem = coupled()
        val objective = Objective { s ->
            val gap = s.approximateRealValue(1) - 7.3
            gap * gap + s.intValue(0)
        }

        val incumbents = LocalSearchSolver(problem)
            .improvements(objective, LocalSearchParams(maxFlips = 500, randomSeed = 1))
            .filterIsInstance<MinimizeResult.WithSample>().toList()

        assertTrue(incumbents.isNotEmpty())
        for (r in incumbents) {
            assertEquals(objective.evaluate(r.sample), r.objectiveValue)
            assertIs<Verification.Accepted<*, *>>(verifyRealCoordinates(problem, r.sample))
        }
    }

    @Test
    fun `every kind of score should descend its real columns to a minimum inside their bounds`() {
        fun curve(x: Double, y: Double) = (x - 3.7) * (x - 3.7) + (y - 6.1) * (y - 6.1)
        fun of(s: Sample) = curve(s.approximateRealValue(0), s.approximateRealValue(1))
        val scalar = Objective(::of)
        val batch = object : BatchObjective {
            override val batchLimit: Int = 16
            override fun evaluate(sample: Sample): Double = of(sample)
            override fun evaluateBatch(samples: List<Sample>, scores: DoubleArray) {
                for (i in samples.indices) scores[i] = of(samples[i])
            }
        }
        val incremental = object : IncrementalObjective {
            override fun evaluate(sample: Sample): Double = of(sample)
            override fun deltaIfApplied(assignment: Assignment, move: Move): Double {
                val at = DoubleArray(2) { assignment.realValue(it) }
                val before = curve(at[0], at[1])
                val parts = if (move is Move.Compound) move.parts else listOf(move)
                for (part in parts) if (part is Move.RealSet) at[part.varId] = part.newValue
                return curve(at[0], at[1]) - before
            }
        }

        val found = listOf(scalar, batch, incremental).map { objective ->
            assertIs<MinimizeResult.BestFound>(
                LocalSearchSolver(realBox(2)).minimize(objective, realStart(80, 0.0, 0.0)),
            ).objective
        }

        for (value in found) assertTrue(value < 1e-8, "reached $found")
    }

    @Test
    fun `annealing should descend a real column`() {
        val objective = Objective { s -> abs(s.approximateRealValue(0) - 3.7) }
        val solver = LocalSearchSolver(realLine(), SimulatedAnnealing.optimizer(Geometric(1.0, 0.9, 1e-6)))

        val result = solver.minimize(objective, realStart(400, 0.0))

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objective < 1e-2)
    }

    @Test
    fun `descent should follow a tight row to the best point on it`() {
        val problem = realBox(2, realRow(LinearOp.LE, 1.0, 1.0, 1.0))
        val objective = Objective { s ->
            val x = s.approximateRealValue(0) - 0.8
            val y = s.approximateRealValue(1) - 0.7
            x * x + y * y
        }

        val result = LocalSearchSolver(problem).minimize(objective, realStart(80, 1.0, 0.0))

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objective < 0.125 + 1e-8)
    }

    @Test
    fun `descent should pass a corner where two tight rows stop every pair of columns`() {
        val problem = realBox(3, realRow(LinearOp.LE, 1.0, 1.0, 1.0, 0.0), realRow(LinearOp.LE, 1.0, 1.0, 0.0, 1.0))
        val objective = Objective { s ->
            -3.0 * s.approximateRealValue(0) - s.approximateRealValue(1) - s.approximateRealValue(2)
        }

        val result = LocalSearchSolver(problem).minimize(objective, realStart(20, 0.0, 1.0, 1.0))

        assertEquals(-3.0, assertIs<MinimizeResult.BestFound>(result).objective, 1e-9)
    }

    @Test
    fun `mixture shares should descend together along their equation`() {
        val problem = realBox(3, realRow(LinearOp.EQ, 1.0, 1.0, 1.0, 1.0))
        val shares = doubleArrayOf(0.2, 0.3, 0.5)
        val objective = Objective { s ->
            shares.indices.sumOf { (s.approximateRealValue(it) - shares[it]).let { gap -> gap * gap } }
        }

        val incumbents = LocalSearchSolver(problem).improvements(objective, realStart(80, 1.0, 0.0, 0.0))
            .filterIsInstance<MinimizeResult.WithSample>().toList()

        assertTrue(incumbents.last().objectiveValue < 1e-8)
        for (r in incumbents) assertIs<Verification.Accepted<*, *>>(verifyRealCoordinates(problem, r.sample))
    }

    @Test
    fun `a model read within a tolerance should descend past columns that make way`() {
        val rows = arrayOf(realRow(LinearOp.LE, 0.0, 1.0, -1.0, 0.0), realRow(LinearOp.LE, 0.0, 0.0, 1.0, -2.0))
        val problem = tolerantReals(rows, DoubleArray(3), DoubleArray(3) { 10.0 }).bake()

        val result = LocalSearchSolver(problem).minimize(scoreOf(0, 7.3), realStart(60, 0.0, 0.0, 0.0))

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objective < 1e-6)
    }

    @Test
    fun `a score of a defined real should descend through the columns that define it`() {
        val open = Double.POSITIVE_INFINITY
        val problem = Problem(
            0, 0, emptyArray(), arrayOf(realRow(LinearOp.EQ, 0.0, 2.0, -1.0)), numRealVars = 2,
            realLower = doubleArrayOf(0.0, -open), realUpper = doubleArrayOf(10.0, open),
        ).bake()

        val result = LocalSearchSolver(problem).minimize(scoreOf(1, 7.3), realStart(60, 0.0, 0.0))

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objective < 1e-6)
    }

    @Test
    fun `columns the score does not read should make way for one it does`() {
        val problem = realBox(3, realRow(LinearOp.LE, 0.0, 1.0, -1.0, 0.0), realRow(LinearOp.LE, 0.0, 0.0, 1.0, -2.0))

        val result = LocalSearchSolver(problem).minimize(scoreOf(0, 7.3), realStart(60, 0.0, 0.0, 0.0))

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objective < 1e-6)
    }

    @Test
    fun `an unbounded real column should be followed far from its start`() {
        val open = Double.POSITIVE_INFINITY
        val problem = Problem(
            0, 0, emptyArray(), emptyArray(), numRealVars = 1,
            realLower = doubleArrayOf(-open), realUpper = doubleArrayOf(open),
        ).bake()

        val result = LocalSearchSolver(problem).minimize(scoreOf(0, 123_456.7), realStart(60, 0.0))

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objective < 1e-2)
    }

    @Test
    fun `a score of a product and both operands should descend to its minimum`() {
        val problem = Problem(
            0, 0, emptyArray(), arrayOf<Factor>(Product.real(0, 1, 2)), numRealVars = 3,
            realLower = DoubleArray(3), realUpper = doubleArrayOf(10.0, 10.0, 100.0),
        ).bake()
        val target = doubleArrayOf(2.0, 3.0, 6.0)
        val objective = Objective { s ->
            target.indices.sumOf { (s.approximateRealValue(it) - target[it]).let { gap -> gap * gap } }
        }

        val incumbents = LocalSearchSolver(problem).improvements(objective, realStart(80, 1.0, 1.0, 1.0))
            .filterIsInstance<MinimizeResult.WithSample>().toList()

        assertTrue(incumbents.last().objectiveValue < 1e-5)
        for (r in incumbents) assertIs<Verification.Accepted<*, *>>(verifyRealCoordinates(problem, r.sample))
    }

    @Test
    fun `an infeasible start should be completed nearest to itself`() {
        val params = fromZero(maxFlips = 10)
            .copy(initialAssignment = Sample(BooleanArray(0), longArrayOf(1), doubleArrayOf(2.0, 5.0)))

        val first = LocalSearchSolver(coupled()).improvements(Objective { 0.0 }, params)
            .filterIsInstance<MinimizeResult.WithSample>().first().sample

        assertEquals(1L, first.intValue(0))
        assertEquals(2.0, abs(first.approximateRealValue(0) - 2.0) + abs(first.approximateRealValue(1) - 5.0))
    }

    @Test
    fun `restarts should redraw the real columns of a scored walk`() {
        val objective = Objective { s -> abs(s.approximateRealValue(0) - 7.0) }
        val start = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0))

        val result = LocalSearchSolver(realLine())
            .minimize(objective, LocalSearchParams(maxFlips = 1_000, randomSeed = 1, initialAssignment = start))

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objective < 1.0)
    }

    @Test
    fun `completions that undo each move should spend the resample allowance`() {
        val restarts = LuredRestart()

        lured(restarts, Objective { abs(it.approximateRealValue(0) - 1.0) })

        assertTrue(restarts.anchors.isNotEmpty())
    }

    @Test
    fun `a completed point should be refused at its own score`() {
        val restarts = LuredRestart()
        val objective = Objective { abs(it.approximateRealValue(0) - 1.0) }

        lured(restarts, objective)

        for ((sample, score) in restarts.optima) assertEquals(objective.evaluate(sample), score)
        assertEquals(setOf(0.0), restarts.anchors.map { assertNotNull(it).approximateRealValue(0) }.toSet())
    }

    @Test
    fun `a linear walk should start each restart as it does without real columns`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(3, 1, 2))
        val starts = listOf(0, 2).map { reals ->
            val problem = Problem(
                0, 3, Array(3) { IntDomain(0, 50) },
                arrayOf<Factor>(Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 13)),
                numRealVars = reals, realLower = DoubleArray(reals), realUpper = DoubleArray(reals) { 1.0 },
            ).bake()
            val restarts = object : RestartPolicy {
                val starts = ArrayList<List<Long>>()
                override fun shouldRestart(stepsSinceLastRestart: Int): Boolean = false
                override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
                    state.restart()
                    starts.add(state.assignment.snapshot().ints.toList())
                }
            }
            LocalSearchSolver(
                problem, restartPolicy = restarts,
                completion = if (reals == 0) null else LeafRealCompletion(problem, objective),
            ).minimize(objective, LocalSearchParams(maxFlips = 600, randomSeed = 3))
            restarts.starts.take(4)
        }

        assertEquals(4, starts[0].size)
        assertEquals(starts[0], starts[1])
    }

    // `y = x + k` over an integer `k` and reals `x` and `y`.
    private fun coupled() = Problem(
        0, 1, arrayOf(IntDomain(0, 9)),
        arrayOf<Factor>(
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.EQ, 0.0),
        ),
        numRealVars = 2, realLower = doubleArrayOf(0.0, 0.0), realUpper = doubleArrayOf(10.0, 20.0),
    ).bake()

    private fun realLine() = realBox(1)

    private fun realBox(count: Int, vararg factors: Factor) = Problem(
        0, 0, emptyArray(), arrayOf(*factors),
        numRealVars = count, realLower = DoubleArray(count), realUpper = DoubleArray(count) { 10.0 },
    ).bake()

    private fun realRow(op: LinearOp, bound: Double, vararg weights: Double): Factor = Linear.real(
        intArrayOf(), doubleArrayOf(), IntArray(weights.size) { it }, weights, op, bound,
    )

    private fun realStart(maxFlips: Long, vararg reals: Double) = LocalSearchParams(
        maxFlips = maxFlips, randomSeed = 1, initialAssignment = Sample(BooleanArray(0), LongArray(0), reals),
    )

    private fun scoreOf(real: Int, target: Double) = object : ScopedObjective {
        override val support: ObjectiveSupport = ObjectiveSupport(reals = intArrayOf(real))
        override fun evaluate(sample: Sample): Double = abs(sample.approximateRealValue(real) - target)
    }

    // Walks from 0, where every move goes to 1 and its completion lands on 3.
    private fun lured(restarts: RestartPolicy, objective: Objective) {
        val source = object : MoveSource {
            override val id = MoveSourceId("lure")
            override val phase = Phase.Feasible
            override val pool = Pool.NoiseEligible
            override fun generate(state: LocalSearchState, sink: MoveSink) = sink.addRealSet(0, 1.0)
        }
        LocalSearchSolver(
            realLine(),
            SourceDrivenStrategy(
                listOf(ConfiguredSource(source)), acceptance = AcceptanceRule.GreedyDescent,
                feasibleDescent = FeasibleDescent.SelfOwned, feasibleResampleCap = 3,
            ),
            restartPolicy = restarts,
            completion = { candidate, _ ->
                val kept = candidate.approximateRealValue(0) == 0.0
                Completion.Witness(if (kept) candidate else candidate.copy(reals = doubleArrayOf(3.0)))
            },
        ).minimize(
            objective,
            LocalSearchParams(
                maxFlips = 40, randomSeed = 1,
                initialAssignment = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0)),
            ),
        )
    }

    private class LuredRestart : RestartPolicy {
        val anchors = ArrayList<Sample?>()
        val optima = ArrayList<Pair<Sample, Double>>()
        override fun shouldRestart(stepsSinceLastRestart: Int): Boolean = false
        override fun onLocalOptimum(state: LocalSearchState, sample: Sample, objective: Double) {
            optima.add(sample to objective)
        }
        override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
            anchors.add(bestSoFar)
            state.assignment.setReal(0, 0.0)
            state.recompute()
        }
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
