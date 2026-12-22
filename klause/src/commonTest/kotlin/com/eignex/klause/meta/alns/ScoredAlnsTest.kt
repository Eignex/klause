package com.eignex.klause.meta.alns

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.meta.alns.AlnsTestFixtures.chainProblem
import com.eignex.klause.meta.alns.AlnsTestFixtures.chainSweep
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectObjective
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectProblem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.BatchObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.ScopedObjective
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class ScoredAlnsTest : RuntimeInitializedTest() {
    // x + y <= 5 leaves (2, 3) and (3, 2) as the two assignments whose product is 6.
    private val grid = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf(
        Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
    )).bake()

    // Scores 36, far from the optimum of 2.
    private val origin = LocalSearchParams(
        maxFlips = 200L, randomSeed = 1L, initialAssignment = Sample(BooleanArray(0), longArrayOf(0, 0)),
    )

    @Test
    fun `complete repairs should reach the brute force optimum of a caller score`() {
        val objective = Objective(::productScore)
        val optimum = assertIs<MinimizeResult.Optimal>(BruteForceSolver(grid).minimize(objective, BruteForceParams()))

        val result = repairing(grid, objective).minimize(objective, origin)

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(optimum.objective, best.objective)
        assertContentEquals(optimum.sample.ints, best.sample.ints)
    }

    @Test
    fun `a refused optimum should leave the best admitted point`() {
        val objective = object : SelectiveObjective {
            override fun evaluate(sample: Sample): Double = productScore(sample)
            override fun admits(sample: Sample): Boolean = sample.intValue(0) != 2L
        }

        val result = repairing(grid, objective).minimize(objective, origin)

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(3.0, best.objective)
        assertContentEquals(longArrayOf(3, 2), best.sample.ints)
    }

    @Test
    fun `a model whose feasible points are all refused should end unknown`() {
        val objective = object : SelectiveObjective {
            override fun evaluate(sample: Sample): Double = productScore(sample)
            override fun admits(sample: Sample): Boolean = false
        }

        val result = repairing(grid, objective).minimize(objective, origin)

        assertIs<MinimizeResult.Unknown>(result)
    }

    @Test
    fun `a batch score that differs in its last bits should not reach an incumbent`() {
        val objective = object : BatchObjective {
            override val batchLimit: Int get() = 4
            override fun evaluate(sample: Sample): Double = productScore(sample)
            override fun evaluateBatch(samples: List<Sample>, scores: DoubleArray) {
                for (i in samples.indices) scores[i] = productScore(samples[i]) * (1.0 - 1e-12)
            }
        }
        val exchange = IncumbentExchange.minimizing<Sample>()
        val engines = ScoredAlns(objective, LocalSearchSolver(grid))
        val alns = Alns(
            engines.inner, engines.destroyOperators, listOf(InnerLsRepair()), minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0, maxIterations = 4, flipsPerIteration = 100L, rng = Random(1),
            pooledIncumbents = exchange, scored = engines,
        )

        val best = assertIs<MinimizeResult.BestFound>(alns.minimize(objective, origin))

        val shared = assertNotNull(exchange.current())
        assertEquals(productScore(best.sample), best.objective)
        assertEquals(productScore(shared.assignment), shared.objective)
    }

    @Test
    fun `a better shared incumbent should be adopted at its score`() {
        val objective = Objective(::productScore)
        val shared = Sample(BooleanArray(0), longArrayOf(2, 3))
        val exchange = IncumbentExchange.minimizing<Sample>().apply { offer(shared, productScore(shared)) }
        val engines = ScoredAlns(objective, LocalSearchSolver(grid))
        val alns = Alns(engines.inner, engines.destroyOperators, maxIterations = 0, pooledIncumbents = exchange,
            scored = engines)

        val best = assertIs<MinimizeResult.BestFound>(alns.minimize(objective, origin))

        assertSame(shared, best.sample)
        assertEquals(2.0, best.objective)
    }

    @Test
    fun `a later run should value its starting point afresh`() {
        var penalty = 0.0
        val objective = Objective { productScore(it) + penalty }
        val engines = ScoredAlns(objective, LocalSearchSolver(grid))
        val alns = Alns(engines.inner, engines.destroyOperators, maxIterations = 0, scored = engines)

        val first = alns.minimize(objective, origin)
        penalty = 5.0
        val second = alns.minimize(objective, origin)
        penalty = 9.0
        val sliced = alns.resumable(objective, origin).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1_000L) {}
        }

        assertEquals(listOf<Double?>(36.0, 41.0, 45.0), listOf(first, second, sliced).map { it?.objectiveValue })
    }

    @Test
    fun `slices should publish falling scores down to the optimum`() {
        val objective = Objective(::productScore)
        val published = ArrayList<MinimizeResult.WithSample>()
        var result: MinimizeResult? = null

        repairing(grid, objective).resumable(objective, origin.copy(initialAssignment = null)).use { search ->
            var slices = 0
            while (result == null && slices++ < 100) {
                result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1_000L) { published += it }
            }
        }

        val scores = published.map { it.objective }
        assertEquals(2.0, assertIs<MinimizeResult.BestFound>(assertNotNull(result)).objective)
        assertEquals(scores.distinct().sortedDescending(), scores)
        assertEquals(published.map { productScore(it.sample) }, scores)
    }

    @Test
    fun `a slice that ends while the bootstrap opens should let the next one continue`() {
        var armed = false
        var interrupted = false
        val objective = object : ScopedObjective {
            override val support: ObjectiveSupport
                get() {
                    if (armed) interrupted = true
                    return ObjectiveSupport(ints = intArrayOf(0, 1))
                }
            override fun evaluate(sample: Sample): Double = productScore(sample)
        }
        val alns = repairing(grid, objective)
        armed = true

        alns.resumable(objective, origin.copy(initialAssignment = null)).use { search ->
            assertNull(search.runSlice(ExecutionControl { interrupted }, Long.MAX_VALUE, 1_000L) {})
            var best: Sample? = null
            var slices = 0
            while (!search.isDone && slices++ < 100) {
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1_000L) { best = it.sample }
            }
            assertEquals(2.0, productScore(assertNotNull(best)))
        }
    }

    @Test
    fun `a failing score should reach the caller of a run and of a slice`() {
        val failure = IllegalStateException("score failed")
        var scored = 0
        val objective = Objective { if (++scored > 3) throw failure else productScore(it) }

        val cold = assertFailsWith<IllegalStateException> { repairing(grid, objective).minimize(objective, origin) }
        scored = 0
        val sliced = assertFailsWith<IllegalStateException> {
            repairing(grid, objective).resumable(objective, origin).use { search ->
                repeat(100) { search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1_000L) {} }
            }
        }

        assertSame(failure, cold)
        assertSame(failure, sliced)
    }

    @Test
    fun `a score that reads a real should value the completion it returns`() {
        // x in 0..3 with a real r in 0..10 and x + r <= 5.
        val mixed = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 3)),
            factors = arrayOf(
                Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.LE, 5L),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = Objective { (it.intValue(0) - 2) * (it.intValue(0) - 2) + it.reals[0] / 100.0 }

        val result = repairing(mixed, objective).minimize(objective, origin.copy(initialAssignment = null))

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(2L, best.sample.intValue(0))
        assertEquals(objective.evaluate(best.sample), best.objective)
    }

    @Test
    fun `a linear objective should run the linear search behind the scored entry point`() {
        fun alns() = Alns(LocalSearchSolver(selectProblem()), repairOperators = AlnsTestFixtures.scaledRepairOperators,
            maxIterations = 3, flipsPerIteration = 50L, rng = Random(1))
        val scoredEntry = alns()
        val linearEntry = alns()

        val result = scoredEntry.minimize(selectObjective as Objective, AlnsTestFixtures.starvedBootstrap())
        val reference = linearEntry.minimize(selectObjective, AlnsTestFixtures.starvedBootstrap())

        assertContentEquals(assertNotNull(reference.assignment).bools, assertNotNull(result.assignment).bools)
        assertEquals(linearEntry.iterationLog, scoredEntry.iterationLog)
    }

    @Test
    fun `a support neighbourhood should free the variables a score reads and their inputs`() {
        val chain = chainProblem()
        val problem = Problem(5, 0, emptyArray(), chain.factors.toList()).bake()

        val freed = supportDestroy(problem, 2, chainSweep(chain), operator = 1, fraction = 1.0)

        assertEquals(setOf(0, 1, 2), freed.bools.toSet())
    }

    @Test
    fun `a support cluster should grow from a variable the score reads`() {
        val problem = Problem(4, 0, emptyArray(), listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        )).bake()

        val freed = supportDestroy(problem, 2, sweep = null, operator = 3, fraction = 0.5)

        assertEquals(setOf(2, 3), freed.bools.toSet())
    }

    private fun supportDestroy(
        problem: BakedProblem, read: Int, sweep: DefinitionalSweep?, operator: Int, fraction: Double,
    ): FreedVars {
        val objective = object : ScopedObjective {
            override val support = ObjectiveSupport(bools = intArrayOf(read))
            override fun evaluate(sample: Sample): Double = if (sample.boolValue(read)) 1.0 else 0.0
        }
        val incumbent = Sample(BooleanArray(problem.numBoolVars), LongArray(0))
        return ScoredAlns(objective, LocalSearchSolver(problem), sweep = sweep).destroyOperators[operator]
            .destroy(Random(3), problem, incumbent, LinearObjective(), fraction)
    }

    // Every neighbourhood frees the whole model, so one complete repair settles it.
    private fun repairing(problem: BakedProblem, objective: Objective): Alns {
        val engines = ScoredAlns(objective, LocalSearchSolver(problem), BacktrackSolver(problem))
        return Alns(
            engines.inner, engines.destroyOperators, listOf(BacktrackRepair()), minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0, maxIterations = 3, flipsPerIteration = 100L, rng = Random(1),
            backtrack = engines.backtrack, backtrackParams = BacktrackParams(randomSeed = 1L), scored = engines,
        )
    }
}

// Minimized at (2, 3) with score 2; the runner-up is (3, 2) with score 3.
private fun productScore(sample: Sample): Double {
    val miss = sample.intValue(0) * sample.intValue(1) - 6
    return (miss * miss + sample.intValue(0)).toDouble()
}
