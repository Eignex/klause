package com.eignex.klause.localsearch.strategy

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Element
import com.eignex.klause.intProblem
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.CostShaping
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.localsearch.assignInts
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.MoveSource
import com.eignex.klause.localsearch.movesource.MoveSourceId
import com.eignex.klause.localsearch.movesource.ObjectiveSeed
import com.eignex.klause.localsearch.movesource.Phase
import com.eignex.klause.localsearch.movesource.Pool
import com.eignex.klause.localsearch.movesource.ViolatedRepairs
import com.eignex.klause.localsearch.schedule.Geometric
import com.eignex.klause.localsearch.schedule.ScheduleBundle
import com.eignex.klause.localsearch.schedule.StallSchedule
import com.eignex.klause.localsearch.schedule.WeightSchedule
import com.eignex.klause.localsearch.scoring.MoveScoring
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SourceDrivenStrategyTest {
    @Test
    fun `explicit zero linear shaping should retain neutral objective scores`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignment.setBool(0, true)
        state.shaping.objective = LinearObjective(boolWeights = longArrayOf(1))
        state.shaping.feasibilityGated = CostShaping.Linear(0.0).feasibilityGated
        state.recompute()
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ObjectiveSeed())),
            scoring = MoveScoring.Break,
            acceptance = AcceptanceRule.GreedyDescent,
            feasibleDescent = FeasibleDescent.SelfOwned,
        )

        val move = strategy.pickMove(state)

        assertNull(move)
    }

    @Test
    fun `self owned feasible walks should rank feasible maintained objective moves`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, false))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignment.setBool(2, true)
        state.invariants = DefinitionalSweep.infer(
            problem,
            boolFolds = listOf(
                BoolFoldDefinition(2, intArrayOf(Lit.make(1, false)), true),
            ),
        )?.network(0, 3)
        state.shaping.objective = LinearObjective(boolWeights = longArrayOf(-100, 0, 2))
        state.shaping.feasibilityGated = true
        state.recompute()
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ObjectiveSeed())),
            scoring = MoveScoring.Break,
            acceptance = AcceptanceRule.Greedy,
            feasibleDescent = FeasibleDescent.SelfOwned,
        )

        val move = strategy.pickMove(state)

        assertEquals(Move.BoolFlip(1), move)
    }

    @Test
    fun `equal Element alternatives should preserve primary choices and random draws`() {
        for (noise in listOf(0.0, 1.0)) {
            val states = listOf(1L, 3L).map { maximum ->
                val problem = intProblem(
                    Element(0, 1, longArrayOf(0, 1, 1, 1), false, 0),
                    IntDomain(0, maximum), IntDomain(1, 1),
                )
                LocalSearchState(LocalSearchModel.open(problem), Random(3)).also {
                    it.assignAndRecompute(0, 1)
                }
            }
            val strategies = states.map {
                SourceDrivenStrategy(
                    sources = listOf(ConfiguredSource(ViolatedRepairs.SINGLE)),
                    acceptance = AcceptanceRule.WalkSatNoise(noise),
                    feasibleDescent = FeasibleDescent.RatchetAsConstraint,
                ).also { it.prioritizePrimaryRepairs = true }
            }

            repeat(8) {
                val primary = strategies[0].pickMove(states[0])
                val expanded = strategies[1].pickMove(states[1])

                assertEquals(Move.IntSet(0, 1), primary)
                assertEquals(primary, expanded, "noise=$noise")
                assertEquals(states[0].rng.nextLong(), states[1].rng.nextLong(), "noise=$noise")
            }
        }
    }

    @Test
    fun `productive primary Element repairs should retain priority across strategy copies`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3).excludeValue(2), IntDomain(9, 9)),
            Element(0, 1, longArrayOf(0, 9, 0, 9), false, 0),
            Linear(longArrayOf(1), intArrayOf(0), LinearOp.NE, 1),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignAndRecompute(0, 9)
        val before = state.cost
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ViolatedRepairs.SINGLE)),
            feasibleDescent = FeasibleDescent.RatchetAsConstraint,
        ).also { it.prioritizePrimaryRepairs = true }

        val move = strategy.copy().pickMove(state)
        state.apply(assertNotNull(move))

        assertEquals(Move.IntSet(0, 1), move)
        assertTrue(state.cost < before)
    }

    @Test
    fun `a better Element alternative should repair the complete assignment`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3).excludeValue(2), IntDomain(1, 1)),
            Element(0, 1, longArrayOf(0, 1, 1, 1), false, 0),
            Linear(longArrayOf(1), intArrayOf(0), LinearOp.NE, 1),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignAndRecompute(0, 1)
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ViolatedRepairs.SINGLE)),
            feasibleDescent = FeasibleDescent.RatchetAsConstraint,
        ).also { it.prioritizePrimaryRepairs = true }

        val move = strategy.pickMove(state)
        state.apply(assertNotNull(move))

        assertEquals(Move.IntSet(0, 3), move)
        assertEquals(0L, state.cost)
        state.recompute()
        assertEquals(0L, state.cost)
    }

    @Test
    fun `refined overload reductions should postpone weight bumps and plateau noise`() {
        for (scoring in MoveScoring.entries) {
            val problem = intProblem(
                Cumulative(
                    intArrayOf(0, 1),
                    longArrayOf(84, 84),
                    longArrayOf(1, 1),
                    1,
                    durationVars = intArrayOf(2, 3),
                ),
                IntDomain(0, 0), IntDomain(0, 0), IntDomain(82, 84), IntDomain(84, 84),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignment.setInt(2, 84)
            state.assignment.setInt(3, 84)
            state.recompute()
            val stall = StallSchedule(1, 0.0, 1.0)
            val strategy = SourceDrivenStrategy(
                sources = emptyList(),
                scoring = scoring,
                schedule = ScheduleBundle(weights = WeightSchedule(bumpAfter = 1), noise = stall),
                feasibleDescent = FeasibleDescent.RatchetAsConstraint,
            )
            strategy.pickMove(state)
            val initialWeight = state.weights.factorWeights[0]

            for (duration in listOf(83L, 82L)) {
                state.apply(Move.IntSet(2, duration))
                strategy.pickMove(state)

                assertEquals(23L, state.cost, "$scoring duration=$duration")
                assertEquals(scoring == MoveScoring.Break, stall.stalled, "$scoring duration=$duration")
                assertEquals(if (scoring == MoveScoring.Break) 1.0 else 0.0, stall.level)
            }
            val expectedWeight = initialWeight + if (scoring == MoveScoring.Break) 2.0 else 0.0
            assertEquals(expectedWeight, state.weights.factorWeights[0], "$scoring")
        }
    }

    @Test
    fun `plateau feedback should preserve integer drops despite fractional increases`() {
        val stall = StallSchedule(1, 0.0, 1.0)
        val cost = 9007199254740993L
        stall.update(0L, cost, 0.0)

        stall.update(1L, cost - 1, 0.9)

        assertEquals(false, stall.stalled)
    }

    @Test
    fun `plateau feedback should re-anchor fractional progress on restart`() {
        val stall = StallSchedule(1, 0.0, 1.0)
        stall.update(2L, 23L, 0.1)

        stall.update(0L, 23L, 0.9)
        stall.update(1L, 23L, 0.8)

        assertEquals(false, stall.stalled)
        stall.update(2L, 23L, 0.8)
        assertTrue(stall.stalled)
    }

    private fun satisfiableProblem(): Problem = intProblem(
        Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 2),
        IntDomain(0, 3), IntDomain(0, 3),
    )

    @Test
    fun `feasible descent should decline an objective-lowering move that breaks feasibility`() {
        // At (1,1), every objective-lowering move breaks x0 + x1 = 2; shaping must preserve feasibility.
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ObjectiveSeed())),
            scoring = MoveScoring.Weighted,
            acceptance = AcceptanceRule.WalkSatNoise(0.0),
            feasibleDescent = FeasibleDescent.SelfOwned,
            feasibleAcceptance = AcceptanceRule.GreedyDescent,
        )
        val state = LocalSearchState(satisfiableProblem().bake(), Random(7))
        state.shaping.objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        state.assignInts(1, 1)
        state.shaping.shapingLambda = 10.0 // a strong objective pull, as an aggressive linear shaping would supply
        state.recompute()
        assertEquals(0L, state.cost, "fixture must start feasible")
        assertNull(
            strategy.pickMove(state),
            "a feasibility-breaking obj-lowering move must never be picked at cost == 0",
        )
    }

    private fun infeasibleRing(): Problem = intProblem(
        arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
        Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 3),
        Linear(intArrayOf(-1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
    )

    @Test
    fun `driver should cool the schedule temperature for a metropolis acceptance`() {
        // A permanently infeasible problem keeps the noise pool non-empty on every pick.
        val temperature = Geometric(initialTemperature = 1.0, coolingRate = 0.9)
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ViolatedRepairs(sampleCount = 4))),
            scoring = MoveScoring.Break,
            acceptance = AcceptanceRule.Metropolis,
            schedule = ScheduleBundle(temperature = temperature),
            feasibleDescent = FeasibleDescent.RatchetAsConstraint,
        )
        val state = LocalSearchState(infeasibleRing().bake(), Random(7))
        state.recompute()
        val t0 = temperature.temperature
        repeat(20) { strategy.pickMove(state)?.let { move -> state.apply(move) } }
        assertTrue(
            temperature.temperature < t0,
            "the driver must step the schedule temperature each Metropolis pick (was $t0)",
        )
    }

    @Test
    fun `empty primary infeasible pool should try stall-gated sources before returning null`() {
        val emptyPrimary = object : MoveSource {
            override val id = MoveSourceId("test:empty-primary")
            override val phase = Phase.Infeasible
            override val pool = Pool.NoiseEligible
            override fun generate(state: LocalSearchState, sink: MoveSink) = Unit
        }
        val escapeSource = object : MoveSource {
            override val id = MoveSourceId("test:escape")
            override val phase = Phase.Infeasible
            override val pool = Pool.NoiseEligible
            override fun generate(state: LocalSearchState, sink: MoveSink) {
                sink.addIntSet(0, 3)
            }
        }
        val strategy = SourceDrivenStrategy(
            sources = listOf(
                ConfiguredSource(emptyPrimary, stallGated = false),
                ConfiguredSource(escapeSource, stallGated = true),
            ),
            schedule = ScheduleBundle(noise = StallSchedule(40, 0.05, 0.4)),
            feasibleDescent = FeasibleDescent.SelfOwned,
        )
        val state = LocalSearchState(infeasibleRing().bake(), Random(7))
        state.recompute()

        val move = strategy.pickMove(state)

        assertEquals(Move.IntSet(0, 3), move)
    }

    // The objective grades setting variable 0, 1, 2 or 3 to one at 2, 1, -1 and 0.
    private fun feasiblePicks(rule: AcceptanceRule, vararg sources: MoveSource): List<Move?> {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 1) }, arrayOf<Factor>())
        val state = LocalSearchState(problem.bake(), Random(7))
        state.shaping.objective = LinearObjective(intCoefficients = longArrayOf(2, 1, -1, 0))
        state.assignAndRecompute(0, 0, 0, 0)
        val strategy = SourceDrivenStrategy(
            sources = sources.map { ConfiguredSource(it) },
            feasibleDescent = FeasibleDescent.SelfOwned,
            feasibleAcceptance = rule,
        )
        return List(8) { strategy.pickMove(state) }
    }

    private fun source(eligibility: Pool, emit: MoveSink.() -> Unit): MoveSource = object : MoveSource {
        override val id = MoveSourceId("test:$eligibility")
        override val phase = Phase.Any
        override val pool = eligibility
        override fun generate(state: LocalSearchState, sink: MoveSink) = sink.emit()
    }

    private val stochasticRules =
        listOf(AcceptanceRule.WalkSatNoise(1.0), AcceptanceRule.ProbSat(), AcceptanceRule.Metropolis)
    private val pair = Move.Compound(listOf(Move.IntSet(2, 1), Move.IntSet(3, 1)))

    @Test
    fun `stochastic rules should draw only noise eligible moves`() {
        val single = source(Pool.NoiseEligible) {
            addIntSet(0, 1)
            addIntSet(1, 1)
        }
        val coordinated = source(Pool.ScoreOnly) { addCompound(pair.parts) }
        for (rule in stochasticRules) {
            val picks = feasiblePicks(rule, single, coordinated)

            assertTrue(picks.all { it == Move.IntSet(0, 1) || it == Move.IntSet(1, 1) }, "$rule picked $picks")
        }
    }

    @Test
    fun `stochastic rules should take the best score only move without noise eligible ones`() {
        val coordinated = source(Pool.ScoreOnly) {
            addIntSet(3, 1)
            addCompound(pair.parts)
        }
        for (rule in stochasticRules) {
            assertEquals(List<Move?>(8) { pair }, feasiblePicks(rule, coordinated), "$rule")
        }
    }

    @Test
    fun `every rule should decline without candidates`() {
        for (rule in stochasticRules + AcceptanceRule.Greedy + AcceptanceRule.GreedyDescent) {
            assertTrue(feasiblePicks(rule).all { it == null }, "$rule")
        }
    }

    @Test
    fun `pick should stop scanning additional candidates once maxPickProbeWork is reached`() {
        // Variable 0 appears in 20 violated rows; evaluating one candidate on var 0 records 20 factor visits.
        val rows = Array<Factor>(20) {
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 3)
        }
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 3), IntDomain(0, 3)), rows)
        // Candidate 0 sets var 0 -> 1 (20 visits); candidate 1 sets var 0 -> 3 (better drop, 20 more visits).
        val many = source(Pool.NoiseEligible) {
            addIntSet(0, 1)
            addIntSet(0, 3)
        }
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(many)),
            acceptance = AcceptanceRule.Greedy,
            feasibleDescent = FeasibleDescent.SelfOwned,
        )

        val uncapped = LocalSearchState(
            problem.bake(), Random(0), LocalSearchTuning.DEFAULT.copy(maxPickProbeWork = 100L),
        )
        uncapped.assignAndRecompute(0, 0)
        assertEquals(Move.IntSet(0, 3), strategy.pickMove(uncapped))

        val capped = LocalSearchState(
            problem.bake(), Random(0), LocalSearchTuning.DEFAULT.copy(maxPickProbeWork = 10L),
        )
        capped.assignAndRecompute(0, 0)
        assertEquals(Move.IntSet(0, 1), strategy.pickMove(capped))
    }

    @Test
    fun `resumable work bounded slice should charge probe evaluation work and yield early`() {
        // 500 factors on variable 0: 9 candidates per pick = 4,500 visits (> 1 node = 4,000 visits).
        val rows = Array<Factor>(500) {
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 10)
        }
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 9)), rows)
        val many = source(Pool.NoiseEligible) {
            for (v in 1L..9L) addIntSet(0, v)
        }
        val engine = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = SourceDrivenStrategy(
                sources = listOf(ConfiguredSource(many)),
                acceptance = AcceptanceRule.Greedy,
                feasibleDescent = FeasibleDescent.SelfOwned,
            ),
            greedyRepairOnRestart = false,
            tuning = LocalSearchTuning.DEFAULT.copy(maxPickProbeWork = 100_000L),
        )
        engine.resumableSolve(LocalSearchParams(randomSeed = 0L, maxFlips = 1_000L)).use { handle ->
            // Offer 1 node (4,000 inspection visits) with no wall-clock deadline; slow evaluation yields early.
            val paused = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)
            assertNull(paused)
            assertTrue(
                handle.auxiliaryWork >= 1L,
                "expected probe evaluation work charged, got ${handle.auxiliaryWork}",
            )
            assertTrue(handle.stats.ls.moves.sum < 50.0, "expected early slice yield, got ${handle.stats.ls.moves.sum}")
        }
    }

    @Test
    fun `resumable one node slice should still apply a move when first candidate exceeds slice visits`() {
        // 4,100 factors on variable 0 exceeds 1 node (4,000 visits) on the very first candidate.
        val rows = Array<Factor>(4_100) {
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1)
        }
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), rows)
        val single = source(Pool.NoiseEligible) { addIntSet(0, 1) }
        val engine = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = SourceDrivenStrategy(
                sources = listOf(ConfiguredSource(single)),
                acceptance = AcceptanceRule.Greedy,
                feasibleDescent = FeasibleDescent.SelfOwned,
            ),
            greedyRepairOnRestart = false,
            tuning = LocalSearchTuning.DEFAULT.copy(maxPickProbeWork = 100_000L),
        )
        val params = LocalSearchParams(
            randomSeed = 0L,
            maxFlips = 10L,
            initialAssignment = Sample(BooleanArray(0), longArrayOf(0), DoubleArray(0)),
        )
        engine.resumableSolve(params).use { handle ->
            var result: SolveResult? = null
            var slices = 0
            while (result == null && slices++ < 20) {
                result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)
            }
            assertNotNull(result, "expected forward progress across 1-node slices")
            assertTrue(handle.stats.ls.moves.sum >= 1.0, "expected at least one move applied")
        }
    }
}
