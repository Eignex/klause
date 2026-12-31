package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.Optimizer
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.intPlusRealProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.meta.alns.AlnsTestFixtures.NoFeasibleLs
import com.eignex.klause.meta.alns.AlnsTestFixtures.SELECT_DEAREST
import com.eignex.klause.meta.alns.AlnsTestFixtures.SELECT_WEIGHTS
import com.eignex.klause.meta.alns.AlnsTestFixtures.opening
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectAlns
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectExchangeHolding
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectObjective
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectOptimum
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectProblem
import com.eignex.klause.meta.alns.AlnsTestFixtures.starvedBootstrap
import com.eignex.klause.portfolio.TrackingResumableSearch
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.DeducedRestrictions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.validation.finite.finiteWitnessVerifier
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNotSame
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class AlnsSeedTest {
    @Test
    fun `available incumbents should start repair without bootstrapping`() {
        val problem = selectProblem()
        val seed = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        val improved = selectOptimum()
        for (retained in listOf(false, true)) {
            for (shared in listOf(false, true)) {
                var repairs = 0
                val inner = object : Optimizer<LocalSearchParams> by NoFeasibleLs(problem) {
                    override fun minimize(objective: Objective, params: LocalSearchParams) = error("bootstrap")
                }
                val alns = Alns(
                    inner = inner,
                    pooledIncumbents = selectExchangeHolding(seed).takeIf { shared },
                    destroyOperators = listOf(DestroyOperator.Random),
                    repairOperators = listOf(
                        RepairOperator {
                            repairs++
                            assertEquals(seed, it.incumbent)
                            improved
                        },
                    ),
                    minDestroyFraction = 1.0,
                    maxDestroyFraction = 1.0,
                    maxIterations = 1,
                    flipsPerIteration = 8,
                )
                val params = LocalSearchParams(
                    randomSeed = 0L,
                    initialAssignment = seed.takeUnless { shared }, maxInstructions = 8,
                )

                val result = if (retained) {
                    alns.resumable(selectObjective, params).use {
                        assertNotNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE) {})
                    }
                } else {
                    alns.minimize(selectObjective, params)
                }

                assertEquals(improved, result.assignment)
                assertEquals(1, repairs)
            }
        }
    }

    @Test
    fun `a mixed seed should reach an improving exact source witness through neighborhood repair`() {
        val problem = intPlusRealProblem(LinearOp.GE, 1.0, IntDomain(0, 1), realUpper = 1.0).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1), realCoefficients = doubleArrayOf(10.0))
        val seed = Sample(BooleanArray(0), longArrayOf(0), doubleArrayOf(1.0), listOf(BigFraction.ONE))
        for (shared in listOf(false, true)) {
            val exchange = IncumbentExchange.minimizing<Sample>().apply { offer(seed, 10.0) }
            val alns = Alns(
                inner = NoFeasibleLs(problem),
                backtrack = BacktrackSolver.withLp(problem),
                backtrackParams = BacktrackParams(randomSeed = 3),
                pooledIncumbents = exchange.takeIf { shared },
                repairOperators = listOf(BacktrackRepair(maxDecisions = 8)),
                minDestroyFraction = 1.0,
                maxDestroyFraction = 1.0,
                maxIterations = 1,
                flipsPerIteration = 8,
                rng = Random(3),
            )
            val incumbents = mutableListOf<Double>()
            val handle = assertIs<InstructionSlicedSearch>(
                alns.resumable(
                    objective,
                    LocalSearchParams(
                        randomSeed = 0L,
                        initialAssignment = seed.takeUnless { shared },
                        maxInstructions = 8,
                    ),
                ),
            )

            val result = handle.use {
                assertNotNull(
                    it.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 8)) { found ->
                        incumbents += objective.evaluate(found.sample)
                    },
                )
            }

            val sample = assertNotNull(result.assignment)
            assertEquals(listOf(10.0, 1.0), incumbents)
            assertEquals(BigFraction.ONE, objective.evaluateExact(sample))
            assertIs<Verification.Accepted<*, *>>(
                finiteWitnessVerifier(problem, objective).verify(Candidate(sample, 1.0)),
            )
        }
    }

    @Test
    fun `an incumbent arriving between slices should release both bootstrap handles before repair`() {
        val problem = selectProblem()
        val exchange = IncumbentExchange.minimizing<Sample>()
        var repairs = 0
        val cp = TrackingResumableSearch(null)
        val ls = TrackingResumableSearch(null)
        val backtrack = BacktrackSolver(problem).opening(cp)
        val inner = NoFeasibleLs(problem).opening(ls)
        val alns = Alns(
            inner = inner,
            backtrack = backtrack,
            pooledIncumbents = exchange,
            repairOperators = listOf(
                RepairOperator {
                    assertEquals(1, cp.closes)
                    assertEquals(1, ls.closes)
                    repairs++
                    it.incumbent
                },
            ),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            maxIterations = 1,
            flipsPerIteration = 50,
        )
        val handle = assertIs<InstructionSlicedSearch>(alns.resumable(selectObjective,
            LocalSearchParams(randomSeed = 0L)))
        assertNull(handle.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 50)) {})
        exchange.offer(Sample(BooleanArray(0), LongArray(0)), 1000.0)
        assertNull(handle.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 50)) {})
        val seed = selectOptimum()
        exchange.offer(seed, selectObjective.evaluate(seed))
        assertNull(handle.runSlice(SliceAllowance(ExecutionControl { true }, Long.MAX_VALUE, instructions = 50)) {})
        assertEquals(0, cp.closes)
        val result = assertNotNull(handle.runSlice(
            SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 50),
        ) {})
        handle.close()
        handle.close()

        assertEquals(seed, result.assignment)
        assertEquals(2, cp.sliceCount)
        assertEquals(2, ls.sliceCount)
        assertEquals(1, cp.closes)
        assertEquals(1, ls.closes)
        assertEquals(1, repairs)
    }

    @Test
    fun `a verified seed with rounded telemetry should keep its original objective`() {
        val problem = selectProblem()
        val seed = selectOptimum()
        val value = selectObjective.evaluate(seed)
        val rounded = Double.fromBits(value.toBits() + 1)
        assertIs<Verification.Accepted<*, *>>(
            finiteWitnessVerifier(problem, selectObjective).verify(Candidate(seed, rounded)),
        )
        val exchange = IncumbentExchange.minimizing<Sample>().apply { offer(seed, rounded) }

        val result = assertIs<MinimizeResult.BestFound>(
            Alns(NoFeasibleLs(problem), maxIterations = 0, pooledIncumbents = exchange)
                .minimize(selectObjective, LocalSearchParams(randomSeed = 0L)),
        )

        assertEquals(seed, result.sample)
        assertEquals(value, result.objective)
        assertEquals(1L, assertNotNull(exchange.current()).version)
    }

    @Test
    fun `compatible pinned shared incumbents should be able to seed repair`() {
        val seed = selectOptimum()
        val params = LocalSearchParams(
            randomSeed = 0L,
            assumptions = Assumptions(bools = mapOf(0 to seed.boolValue(0))),
        )
        val result = Alns(
            NoFeasibleLs(selectProblem()),
            maxIterations = 0,
            pooledIncumbents = selectExchangeHolding(seed),
        ).minimize(selectObjective, params)

        assertEquals(seed, result.assignment)
    }

    @Test
    fun `a scoped inner session should validate its seed through bootstrap`() {
        val problem = selectProblem()
        val inner = LocalSearchSolver(problem)
        val seed = selectOptimum()
        inner.session().use { scoped ->
            scoped.push(Assumptions(bools = SELECT_DEAREST.associateWith { true }))
            val alns = Alns(inner, session = scoped, maxIterations = 0)

            val result = alns.minimize(
                selectObjective,
                LocalSearchParams(
                    initialAssignment = seed,
                    maxFlips = 1,
                    randomSeed = 3,
                ),
            )

            val sample = assertNotNull(result.assignment)
            assertTrue(SELECT_DEAREST.all { sample.boolValue(it) })
        }
    }

    @Test
    fun `deduced restrictions should admit only compatible supplied incumbents without exact pins`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyList<Factor>()).bake()
        val restrictions = listOf(
            Assumptions.None.withTightenedMin(0, 1) to 0L,
            Assumptions.None.withTightenedMax(0, 1) to 2L,
            Assumptions.None.withIntHole(0, 0) to 0L,
            Assumptions(
                IntArray(0),
                BooleanArray(0),
                IntArray(0),
                LongArray(0),
                DeducedRestrictions(
                    intSetKeys = intArrayOf(0),
                    intSetOffsets = intArrayOf(0, 1),
                    intSetValues = longArrayOf(1),
                ),
            ) to 0L,
        )
        for ((assumptions, excluded) in restrictions) {
            for (value in listOf(excluded, 1L)) {
                val seed = Sample(BooleanArray(0), longArrayOf(value))
                val result = Alns(NoFeasibleLs(problem), maxIterations = 0).minimize(
                    LinearObjective(intCoefficients = longArrayOf(1)),
                    LocalSearchParams(randomSeed = 0L, initialAssignment = seed, assumptions = assumptions),
                )

                if (value == excluded) {
                    assertIs<MinimizeResult.Unknown>(result)
                } else {
                    assertEquals(seed, result.assignment)
                }
            }
        }
    }

    @Test
    fun `a worse shared incumbent should not replace a supplied seed`() {
        val seed = selectOptimum()
        val worse = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        val result = Alns(
            NoFeasibleLs(selectProblem()),
            maxIterations = 0,
            pooledIncumbents = selectExchangeHolding(worse),
        ).minimize(
            selectObjective,
            LocalSearchParams(randomSeed = 0L, initialAssignment = seed),
        )

        assertEquals(seed, result.assignment)
    }

    @Test
    fun `seed ordering should preserve exact improvements hidden by rounded telemetry`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyList<Factor>()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1), constant = 9_007_199_254_740_992)
        val supplied = Sample(BooleanArray(0), longArrayOf(1))
        val improved = Sample(BooleanArray(0), longArrayOf(0))
        val exchange = IncumbentExchange.minimizing<Sample>().apply { offer(improved, objective.evaluate(improved)) }

        val result = Alns(NoFeasibleLs(problem), maxIterations = 0, pooledIncumbents = exchange).minimize(
            objective,
            LocalSearchParams(randomSeed = 0L, initialAssignment = supplied),
        )

        assertEquals(objective.evaluate(supplied), objective.evaluate(improved))
        assertEquals(improved, result.assignment)
    }

    @Test
    fun `real seeds should require the configured source guarantee and full finite coordinates`() {
        val problem = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val approximate = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.5))
        val exact = approximate.copy(
            reals = doubleArrayOf(0.5),
            exactReals = listOf(BigFraction.ofLong(2).reciprocal()),
        )
        val missingReal = Sample(BooleanArray(0), LongArray(0))
        val nanReal = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(Double.NaN))
        val cases = listOf(
            Triple(false, approximate, false),
            Triple(true, approximate, true),
            Triple(false, exact, true),
            Triple(true, missingReal, false),
            Triple(true, nanReal, false),
        )
        for ((tolerance, seed, accepted) in cases) {
            val alns = Alns(NoFeasibleLs(problem), maxIterations = 0).apply {
                incumbentToleranceCheck = if (tolerance) {
                    { sample -> sample.numRealVars == 1 && sample.approximateRealValue(0) == 0.5 }
                } else {
                    null
                }
            }
            val result = alns.minimize(objective, LocalSearchParams(randomSeed = 0L, initialAssignment = seed))

            if (accepted) {
                assertEquals(seed, result.assignment)
            } else {
                assertIs<MinimizeResult.Unknown>(result)
            }
        }
    }

    @Test
    fun `a checked supplied seed should survive invocation expiry before shared polling`() {
        val problem = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val seed = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.5))
        var checked = false
        var polls = 0
        val inner = object : Optimizer<LocalSearchParams> by NoFeasibleLs(problem) {
            override fun minimize(objective: Objective, params: LocalSearchParams) = error("bootstrap")
        }
        val alns = Alns(inner, maxIterations = 0).apply {
            incumbentToleranceCheck = {
                checked = true
                it.approximateRealValue(0) == 0.5
            }
        }
        val handle = alns.resumable(objective, LocalSearchParams(randomSeed = 0L, initialAssignment = seed))

        val first = handle.runSlice(ExecutionControl { checked && ++polls >= 3 }, Long.MAX_VALUE) {}
        val result = handle.use { first ?: assertNotNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE) {}) }

        assertEquals(seed, result.assignment)
    }

    @Test
    fun `alns should offer its accepted incumbents to the shared exchange`() {
        val exchange = IncumbentExchange.minimizing<Sample>()

        val sample = selectAlns(exchange).minimize(selectObjective, LocalSearchParams(maxFlips = 200L, randomSeed = 1L))
            .assignment

        assertNotNull(sample)
        val standing = assertNotNull(exchange.current(), "at least the initial incumbent must be installed")
        assertEquals(selectObjective.evaluate(sample), standing.objective)
    }

    @Test
    fun `alns should adopt a better published solution before destroying`() {
        val optimal = selectOptimum()
        val exchange = selectExchangeHolding(optimal)
        val sample = selectAlns(exchange).minimize(selectObjective, starvedBootstrap()).assignment
        assertSame(optimal, sample, "the published optimum, not a locally-found equal, is the reported best")
    }

    @Test
    fun `alns should not import a published solution under assumption pins`() {
        val optimal = selectOptimum()
        val exchange = selectExchangeHolding(optimal)
        val params = starvedBootstrap().copy(assumptions = Assumptions(bools = SELECT_DEAREST.associateWith { true }))
        val sample = selectAlns(exchange).minimize(selectObjective, params).assignment
        assertNotNull(sample)
        assertNotSame(optimal, sample, "a foreign full assignment may violate the pins, so none is imported")
    }
}
