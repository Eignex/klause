package com.eignex.klause.localsearch

import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.MoveSource
import com.eignex.klause.localsearch.movesource.MoveSourceId
import com.eignex.klause.localsearch.movesource.Phase
import com.eignex.klause.localsearch.movesource.Pool
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.search.ResumableCandidateCompletion
import com.eignex.klause.theory.completion.LeafRealCompletion
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LocalSearchEngineCompletionTest {
    private fun repairSource(name: String, target: (Long) -> Long) = object : MoveSource {
        override val id = MoveSourceId(name)
        override val phase = Phase.Infeasible
        override val pool = Pool.NoiseEligible
        override fun generate(state: LocalSearchState, sink: MoveSink) {
            sink.addIntSet(0, target(state.assignment.intValue(0)))
        }
    }

    private fun restartAt(finite: Long, real: Double) = object : RestartPolicy {
        override fun shouldRestart(stepsSinceLastRestart: Int) = false
        override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
            state.assignment.setInt(0, finite)
            state.assignment.setReal(0, real)
            state.recompute()
        }
    }

    private fun mixedSearch(
        problem: Problem,
        source: MoveSource? = null,
        acceptance: AcceptanceRule = AcceptanceRule.Greedy,
        restartPolicy: RestartPolicy = FixedCadenceRestart(),
        tuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        completion: CandidateCompletion,
    ) = LocalSearchEngine(
        LocalSearchModel.open(problem),
        strategy = SourceDrivenStrategy(
            listOfNotNull(source).map { ConfiguredSource(it) },
            acceptance = acceptance,
            feasibleDescent = FeasibleDescent.SelfOwned,
        ),
        restartPolicy = restartPolicy,
        greedyRepairOnRestart = false,
        completion = completion,
        tuning = tuning,
    )

    private val realObjective = LinearObjective(realCoefficients = doubleArrayOf(1.0))

    private fun startingAt(finite: Long, maxInstructions: Long) = LocalSearchParams(
        randomSeed = 0L,
        maxInstructions = maxInstructions,
        initialAssignment = Sample(BooleanArray(0), longArrayOf(finite), doubleArrayOf(0.0)),
    )

    @Test
    fun `finite repairs should complete eligible mixed starts before zero floating residual`() {
        for (realCoefficient in listOf(0.0, 10.0)) {
            val search = mixedSearch(
                mixedProblem(finiteMinimum = 2),
                repairSource("finite-start-repair") { 2L },
            ) { candidate, _ ->
                Completion.Witness(candidate.copy(reals = doubleArrayOf(0.5)), work = 4)
            }

            val result = search.improvements(
                LinearObjective(intCoefficients = longArrayOf(1), realCoefficients = doubleArrayOf(realCoefficient)),
                startingAt(0, maxInstructions = 5), null,
            ).last()

            val best = assertIs<MinimizeResult.BestFound>(result)
            assertEquals(2L, best.sample.intValue(0))
            assertEquals(0.5, best.sample.approximateRealValue(0))
        }
    }

    @Test
    fun `changed restart poses should receive completion before the first mixed incumbent`() {
        val search = mixedSearch(
            mixedProblem(finiteMinimum = 2),
            restartPolicy = restartAt(2, 0.0),
        ) { candidate, _ ->
            Completion.Witness(candidate.copy(reals = doubleArrayOf(0.5)), work = 4)
        }

        val result = search.improvements(realObjective, startingAt(0, maxInstructions = 5), null).last()

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(2L, best.sample.intValue(0))
        assertEquals(0.5, best.sample.approximateRealValue(0))
    }

    @Test
    fun `repaired mixed start completion should resume with the same finite coordinates`() {
        val source = repairSource("resumable-finite-start-repair") { if (it == 0L) 2L else 3L }
        val attempted = mutableListOf<Long>()
        var expired = false
        val search = mixedSearch(mixedProblem(finiteMinimum = 2), source) { candidate, _ ->
            attempted += candidate.intValue(0)
            if (attempted.size == 1) {
                expired = true
                Completion.Undecided(work = 2)
            } else {
                Completion.Witness(candidate.copy(reals = doubleArrayOf(0.5)), work = 2)
            }
        }

        search.resumable(realObjective, startingAt(0, maxInstructions = 5)).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1L) {})
            assertFalse(handle.isDone)
            expired = false

            val best = assertIs<MinimizeResult.BestFound>(
                handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertEquals(listOf(2L, 2L), attempted)
            assertEquals(2L, best.sample.intValue(0))
            assertEquals(0.5, best.sample.approximateRealValue(0))
        }
    }

    @Test
    fun `an exhausted repair allowance should not start mixed completion`() {
        val source = repairSource("exhausted-finite-start-repair") { 2L }
        val search = mixedSearch(mixedProblem(finiteMinimum = 2), source) { _, _ ->
            error("completion must not start after the allowance is exhausted")
        }

        val result = search.improvements(realObjective, startingAt(0, maxInstructions = 1), null).last()

        assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.Unknown>(result).reason)
    }

    @Test
    fun `startup eligibility should charge domain factor and snapshot inspections`() {
        val state = LocalSearchState(LocalSearchModel.open(mixedProblem(finiteMinimum = 2)), kotlin.random.Random(3))
        state.assignment.setInt(0, 2)
        state.assignment.setReal(0, 0.0)
        state.recompute()
        var visits = 0L
        val work = WorkMeter { visits += it }

        assertTrue(state.intValuesInDomain(work))
        val candidate = state.completionCandidate(work)

        assertNotNull(candidate)
        assertTrue(visits >= 2L * state.problem.numIntVars + state.problem.numBoolVars +
            state.problem.numRealVars + state.violated.size)
    }

    @Test
    fun `unsuccessful startup completion should be scoped to one search invocation`() {
        var refuting = true
        val search = completionTestEngine { candidate, _ ->
            if (refuting) Completion.Refuted(work = 2)
            else Completion.Witness(candidate.copy(reals = doubleArrayOf(0.5)))
        }
        val params = startingAt(1, maxInstructions = 2)

        val refuted = search.improvements(realObjective, params, null).last()
        refuting = false
        val completed = search.improvements(
            realObjective, params.copy(assumptions = Assumptions.None.withInt(0, 1)), null,
        ).last()

        assertIs<MinimizeResult.Unknown>(refuted)
        assertEquals(1L, assertIs<MinimizeResult.BestFound>(completed).sample.intValue(0))
    }

    @Test
    fun `startup completion work should leave search steps before another numerical attempt`() {
        var steps = 0
        val source = repairSource("funded-finite-start-repair") {
            steps++
            if (it == 1L) 2L else 1L
        }
        val attemptedAt = mutableListOf<Int>()
        val search = mixedSearch(
            mixedProblem(),
            source,
            acceptance = AcceptanceRule.WalkSatNoise(1.0),
        ) { candidate, _ ->
            attemptedAt += steps
            if (attemptedAt.size == 1) {
                Completion.Refuted(work = 4)
            } else {
                Completion.Witness(candidate.copy(reals = doubleArrayOf(0.5)), work = 1)
            }
        }

        val result = search.improvements(realObjective, startingAt(1, maxInstructions = 10), null).last()

        assertIs<MinimizeResult.BestFound>(result)
        assertEquals(0, attemptedAt.first())
        assertTrue(attemptedAt.last() >= 4)
    }

    @Test
    fun `consecutive refutations should leave more repair steps for reaching a feasible integer`() {
        var steps = 0
        val source = repairSource("repeated-refutations") {
            steps++
            when (steps) {
                1 -> 0L
                2 -> 1L
                else -> 2L
            }
        }
        val search = mixedSearch(mixedProblem(), source, acceptance = AcceptanceRule.WalkSatNoise(1.0)) { sample, _ ->
            if (sample.intValue(0) == 2L) Completion.Witness(sample.copy(reals = doubleArrayOf(0.5)), work = 1)
            else Completion.Refuted(work = 1)
        }

        val result = search.improvements(realObjective, startingAt(1, maxInstructions = 6), null).last()

        val point = assertIs<MinimizeResult.BestFound>(result).sample
        assertEquals(2L, point.intValue(0))
        assertEquals(0.5, point.approximateRealValue(0))
    }

    private fun tripledColumn(op: LinearOp) = realProblem(
        Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ofLong(3)), op, BigFraction.ONE),
        realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
    )

    @Test
    fun `continuous satisfaction should complete before requiring zero heuristic violation`() {
        val problem = tripledColumn(LinearOp.EQ)
        val search = LocalSearchEngine(LocalSearchModel.of(problem.bake()),
            greedyRepairOnRestart = false, completion = LeafRealCompletion(problem, null))
        val initial = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0))

        val result = search.solve(LocalSearchParams(randomSeed = 0L, maxFlips = 1, initialAssignment = initial), null)

        val point = assertIs<SolveResult.Sat>(result).assignment
        assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), point.exactReals)
    }

    @Test
    fun `an undecided continuous start should remain eligible after a restart`() {
        val problem = tripledColumn(LinearOp.EQ)
        var first = true
        val search = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = SourceDrivenStrategy(emptyList(), feasibleDescent = FeasibleDescent.SelfOwned),
            greedyRepairOnRestart = false,
            completion = { candidate, _ ->
                if (first) {
                    first = false
                    Completion.Undecided(work = 1)
                } else {
                    val third = BigFraction.ofLong(3).reciprocal()
                    val point = candidate.copy(reals = doubleArrayOf(third.toDouble()), exactReals = listOf(third))
                    Completion.Witness(point)
                }
            },
        )

        val result = search.improvements(realObjective, LocalSearchParams(randomSeed = 7L, maxInstructions = 3)).last()

        val point = assertIs<MinimizeResult.BestFound>(result).sample
        assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), point.exactReals)
    }

    @Test
    fun `continuous optimization should resume a paused simplex before publishing its point`() {
        val problem = tripledColumn(LinearOp.GE)
        for (start in listOf(0.0, 1.0)) {
            var opened = false
            val context = LpSolveContext(onQuery = { opened = true })
            val leaf = LeafRealCompletion(problem, realObjective, null, context = context)
            val search = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false,
                completion = leaf)
            val initial = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(start))
            val params = LocalSearchParams(randomSeed = 7L, maxInstructions = 20, initialAssignment = initial)
            val found = mutableListOf<Sample>()

            search.resumable(realObjective, params).use { handle ->
                val slice = SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, pause = Cancellation { opened })
                assertNull(handle.runSlice(slice) { found += it.sample })
                assertTrue(found.isEmpty())

                opened = false
                handle.runSlice(slice) { found += it.sample }

                val point = found.single()
                assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), point.exactReals)
            }
        }
    }

    @Test
    fun `a continuous walk should return unused budget after publishing its only linear completion`() {
        val problem = tripledColumn(LinearOp.GE)
        val search = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false,
            completion = LeafRealCompletion(problem, realObjective))
        val budget = NodeBudget(100)
        val params = LocalSearchParams(randomSeed = 7L, nodeBudget = budget)

        val result = search.improvements(realObjective, params).last()

        val point = assertIs<MinimizeResult.BestFound>(result).sample
        assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), point.exactReals)
        assertFalse(budget.exhausted())
    }

    @Test
    fun `generated mixed optimization starts should receive charged real completion`() {
        val problem = Problem(
            0, 1, arrayOf(IntDomain(1, 1)),
            arrayOf(Linear.exact(intArrayOf(Term.ofRealVar(0), Term.ofIntVar(0)),
                listOf(BigFraction.ofLong(3), BigFraction.MINUS_ONE), LinearOp.EQ, BigFraction.ZERO)),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val search = LocalSearchEngine(LocalSearchModel.of(problem.bake()),
            greedyRepairOnRestart = false, completion = LeafRealCompletion(problem, objective))
        val budget = NodeBudget(100)

        val result = search.improvements(objective,
            LocalSearchParams(maxFlips = 1, nodeBudget = budget, randomSeed = 17), null).last()

        val point = assertIs<MinimizeResult.BestFound>(result).sample
        assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), point.exactReals)
        assertEquals(1L, point.intValue(0))
        assertTrue(budget.spent > 0)
    }

    @Test
    fun `an exhausted allowance should not begin continuous completion`() {
        val problem = tripledColumn(LinearOp.EQ)
        val search = LocalSearchEngine(LocalSearchModel.of(problem.bake()),
            completion = { _, _ -> error("an exhausted allowance cannot begin completion") })
        val params = LocalSearchParams(randomSeed = 0L, nodeBudget = NodeBudget(0))

        val solve = search.solve(params, null)
        val optimize = search.improvements(LinearObjective(realCoefficients = doubleArrayOf(1.0)), params, null).last()

        assertEquals(TerminationReason.BudgetExhausted, assertIs<SolveResult.Unknown>(solve).reason)
        assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.Unknown>(optimize).reason)
        assertEquals(0L, assertNotNull(params.nodeBudget).spent)
    }

    // x + k = 2.5 and x ≤ 1 over a continuous x in [0, 10] and an integer k in [0, 5]: k ≥ 2 and x = 2.5 - k.
    @Test
    fun `cancellation during completion should preserve the candidate`() {
        val initial = Sample(BooleanArray(0), longArrayOf(2), reals = doubleArrayOf(0.5))
        val search = completionTestEngine { candidate, cancellation ->
            if (cancellation()) Completion.Undecided() else Completion.Witness(candidate)
        }
        var polls = 0

        search.resumableSolve(LocalSearchParams(
            randomSeed = 0L,
            maxFlips = 1L, initialAssignment = initial,
        )).use { handle ->
            val paused = handle.runSlice(ExecutionControl { ++polls >= 3 }, Long.MAX_VALUE, -1L)

            assertNull(paused)
            assertFalse(handle.isDone)
            val result = assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
            assertEquals(initial, result.assignment)
        }
    }

    @Test
    fun `optimization should resume a candidate whose completion was cancelled`() {
        val initial = Sample(BooleanArray(0), longArrayOf(2), reals = doubleArrayOf(0.5))
        var expired = false
        var calls = 0
        val search = completionTestEngine { candidate, _ ->
            if (++calls == 1) {
                expired = true
                Completion.Undecided()
            } else {
                Completion.Witness(candidate)
            }
        }
        val found = mutableListOf<Sample>()

        search.resumable(
            LinearObjective(intCoefficients = longArrayOf(1)),
            LocalSearchParams(randomSeed = 0L, maxFlips = 1L, initialAssignment = initial),
        ).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1L) { found += it.sample })
            expired = false
            val result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { found += it.sample }

            assertEquals(initial, assertIs<MinimizeResult.BestFound>(result).sample)
            assertEquals(listOf(initial), found)
        }
    }

    @Test
    fun `a candidate over continuous columns should satisfy its rows within tolerance`() {
        val result = completionTestEngine { candidate, _ ->
            Completion.Witness(
                candidate,
            )
        }.solve(LocalSearchParams(maxFlips = 5_000, randomSeed = 2), null)

        val sample = assertIs<SolveResult.Sat>(result).assignment
        val x = sample.approximateRealValue(0)
        val k = sample.ints[0]
        assertTrue(abs(x + k - 2.5) <= 1e-6 && x <= 1.0 + 1e-6, "x=$x k=$k")
    }

    @Test
    fun `search should continue past a refuted candidate`() {
        var calls = 0
        val result = completionTestEngine { candidate, _ ->
            calls++
            if (calls == 1) Completion.Refuted(intArrayOf(0)) else Completion.Witness(candidate)
        }.solve(LocalSearchParams(maxFlips = 5_000, randomSeed = 2), null)

        assertIs<SolveResult.Sat>(result)
    }

    @Test
    fun `completion work should be charged to the search budget`() {
        var calls = 0
        val result = completionTestEngine { _, _ ->
            calls++
            Completion.Refuted(work = 2_000L)
        }.solve(LocalSearchParams(maxFlips = 5_000, randomSeed = 2), null)

        assertIs<SolveResult.Unknown>(result)
        assertTrue(calls in 1..3, "calls=$calls")
    }

    @Test
    fun `fixed discrete model with no real factors should stop instead of repeating non-witness completions`() {
        val fixed = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(1, 1)),
            factors = emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        fun countCalls(maxFlips: Long): Pair<SolveResult, Int> {
            var calls = 0
            val result = LocalSearchEngine(
                LocalSearchModel.open(fixed),
                completion = CandidateCompletion { _, _ ->
                    calls++
                    Completion.Undecided()
                },
            ).solve(LocalSearchParams(maxFlips = maxFlips, randomSeed = 1), null)
            return result to calls
        }

        val (shortResult, shortCalls) = countCalls(maxFlips = 10)
        val (longResult, longCalls) = countCalls(maxFlips = 100)

        assertIs<SolveResult.Unknown>(shortResult)
        assertIs<SolveResult.Unknown>(longResult)
        assertTrue(shortCalls > 0)
        assertEquals(shortCalls, longCalls)
    }

    @Test
    fun `mixed integer optimization should resume a paused leaf simplex across slices without restarting it`() {
        val problem = mixedProblem(finiteMinimum = 2)
        var queries = 0
        var opened = false
        val context = LpSolveContext(onQuery = {
            queries++
            opened = true
        })
        LeafRealCompletion(problem, realObjective, null, context = context).use { leaf ->
            val search = LocalSearchEngine(
                LocalSearchModel.open(problem),
                greedyRepairOnRestart = false,
                completion = leaf,
            )
            val initial = Sample(BooleanArray(0), longArrayOf(2), doubleArrayOf(0.0))
            val params = LocalSearchParams(randomSeed = 7L, maxInstructions = 20, initialAssignment = initial)
            val found = mutableListOf<Sample>()

            search.resumable(realObjective, params).use { handle ->
                val slice = SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, pause = Cancellation { opened })
                assertNull(handle.runSlice(slice) { found += it.sample })
                val queriesAtPause = queries
                assertTrue(found.isEmpty())
                assertTrue(queriesAtPause > 0)

                opened = false
                handle.runSlice(slice) { found += it.sample }

                assertEquals(queriesAtPause, queries)
                val point = found.single()
                assertEquals(2L, point.intValue(0))
                assertEquals(listOf(BigFraction.ofDouble(0.5)!!), point.exactReals)
            }
        }
    }

    @Test
    fun `restarts before a first witness should retain completion backoff across refuted probes`() {
        val infeasible = longArrayOf(0L, 1L, 3L, 4L, 5L)
        var repairMoves = 0
        var cycle = 0
        fun nextInfeasible(current: Long): Long {
            val candidate = infeasible[cycle++ % infeasible.size]
            return if (candidate == current) infeasible[cycle++ % infeasible.size] else candidate
        }
        val source = repairSource("restart-backoff-repair") { current ->
            repairMoves++
            if (repairMoves >= 85) 2L else nextInfeasible(current)
        }
        val restart = object : RestartPolicy {
            override fun shouldRestart(stepsSinceLastRestart: Int) = stepsSinceLastRestart >= 2
            override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
                val target = if (repairMoves >= 85) 2L else nextInfeasible(state.assignment.intValue(0))
                state.assignment.setInt(0, target)
                state.assignment.setReal(0, 0.0)
                state.recompute()
            }
        }
        val search = mixedSearch(
            mixedProblem(),
            source,
            acceptance = AcceptanceRule.WalkSatNoise(1.0),
            restartPolicy = restart,
        ) { candidate, _ ->
            if (candidate.intValue(0) == 2L) {
                Completion.Witness(candidate.copy(reals = doubleArrayOf(0.5)), work = 1L)
            } else {
                Completion.Refuted(work = 10L)
            }
        }

        val result = search.improvements(realObjective, startingAt(1, maxInstructions = 200), null).last()

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(2L, best.sample.intValue(0))
        assertEquals(0.5, best.sample.approximateRealValue(0))
    }

    @Test
    fun `high violation infeasible states should scale repair interval before re-probing completion`() {
        val rows = Array<Factor>(32) {
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 2.5)
        }
        val highViolation = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 5)),
            factors = rows,
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        fun runWith(tuning: LocalSearchTuning): Pair<Int, Int> {
            var repairMoves = 0
            val source = repairSource("high-violation-repair") {
                repairMoves++
                if (it == 1L) 0L else 1L
            }
            var probes = 0
            val search = mixedSearch(
                highViolation,
                source,
                acceptance = AcceptanceRule.WalkSatNoise(1.0),
                tuning = tuning,
            ) { _, _ ->
                probes++
                Completion.Refuted(work = 10L)
            }
            val result = search.improvements(realObjective, startingAt(1, maxInstructions = 100), null).last()
            assertIs<MinimizeResult.Unknown>(result)
            return probes to repairMoves
        }

        val (scaledProbes, scaledRepairs) = runWith(LocalSearchTuning.DEFAULT)
        val (unscaledProbes, unscaledRepairs) = runWith(
            LocalSearchTuning.DEFAULT.copy(infeasibleCompletionMaxMultiplier = 1L),
        )

        assertTrue(scaledProbes > 0)
        assertTrue(
            scaledProbes < unscaledProbes,
            "expected high-violation scaling to reduce refuted probes: scaled=$scaledProbes unscaled=$unscaledProbes",
        )
        assertTrue(
            scaledRepairs > unscaledRepairs,
            "expected high-violation scaling to allow more repairs: scaled=$scaledRepairs unscaled=$unscaledRepairs",
        )
    }
}

private fun mixedProblem(finiteMinimum: Int? = null): Problem = Problem(
    numBoolVars = 0,
    numIntVars = 1,
    intDomains = arrayOf(IntDomain(0, 5)),
    factors = arrayOf<Factor>(
        Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 2.5),
        Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
    ) + if (finiteMinimum == null) emptyArray() else arrayOf<Factor>(
        Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, finiteMinimum),
    ),
    numRealVars = 1,
    realLower = doubleArrayOf(0.0),
    realUpper = doubleArrayOf(10.0),
)

internal fun completionTestEngine(completion: CandidateCompletion) =
    LocalSearchEngine(LocalSearchModel.of(mixedProblem().bake()), completion = completion)
