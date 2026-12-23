package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.ViolatedRepairs
import com.eignex.klause.localsearch.schedule.RoundLog
import com.eignex.klause.localsearch.schedule.ScheduleBundle
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class RestartPolicyTest {
    @Test
    fun `anchored perturbations should preserve Boolean and integer pins`() {
        val problem = Problem(
            1,
            1,
            arrayOf(IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
            ),
        )
        val pins = Assumptions.None.withBool(0, true).withInt(0, 1)
        val anchor = Sample(booleanArrayOf(true), longArrayOf(1))
        for (kind in PerturbationKind.entries) {
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0), pins)

            anchorAndPerturb(state, anchor, 1, kind)

            assertTrue(state.assignment.boolValue(0))
            assertEquals(1L, state.assignment.intValue(0))
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `an anchored restart of a scored walk should carry real coordinates`() {
        val state = mixed(reals = 2)
        state.scoredGuide = ScoredObjectiveGuide(state, ObjectiveScorer(Objective { 0.0 }))
        val anchor = Sample(BooleanArray(0), LongArray(3), doubleArrayOf(0.25, 0.75))

        AdaptivePerturbationRestart(perturbationStrength = 0).restart(state, anchor)

        assertEquals(listOf(0.25, 0.75), state.assignment.snapshot().reals.toList())
    }

    @Test
    fun `a crossover in a scored walk should inherit real coordinates`() {
        for (linkage in listOf(false, true)) {
            val state = mixed(reals = 2)
            state.scoredGuide = ScoredObjectiveGuide(state, ObjectiveScorer(Objective { 0.0 }))
            val policy = IteratedLocalSearchRestart(populationSize = 2, crossoverRate = 1.0, linkageAware = linkage)
            val parent = Sample(BooleanArray(0), LongArray(3), doubleArrayOf(0.25, 0.75))
            policy.onLocalOptimum(state, parent, 1.0)
            policy.onLocalOptimum(state, parent, 0.0)

            policy.restart(state, null)

            assertEquals(listOf(0.25, 0.75), state.assignment.snapshot().reals.toList())
        }
    }

    @Test
    fun `restarts of an unscored walk should draw nothing for real columns`() {
        val policies = listOf(
            { AdaptivePerturbationRestart(perturbationStrength = 3) },
            { IteratedLocalSearchRestart(perturbationKind = PerturbationKind.BasinHopping) },
            { IteratedLocalSearchRestart(populationSize = 2, crossoverRate = 1.0) },
            { IteratedLocalSearchRestart(populationSize = 2, crossoverRate = 1.0, linkageAware = true) },
        )
        for (open in policies) {
            val (discrete, withReals) = listOf(0, 2).map { reals ->
                val state = mixed(reals)
                val policy = open()
                policy.restart(state, null)
                for (score in listOf(1.0, 0.0)) {
                    policy.onLocalOptimum(state, state.assignment.snapshot(), score)
                    policy.restart(state, state.assignment.snapshot())
                }
                state.assignment.snapshot().ints.toList() to state.rng.nextLong()
            }

            assertEquals(discrete, withReals)
        }
    }

    private fun mixed(reals: Int) = LocalSearchState(
        LocalSearchModel.open(
            Problem(
                0, 3, Array(3) { IntDomain(0, 50) },
                arrayOf<Factor>(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 13)),
                numRealVars = reals, realLower = DoubleArray(reals), realUpper = DoubleArray(reals) { 1.0 },
            ),
        ),
        Random(7),
    )

    @Test
    fun `an anchored restart should not replace caller pins with anchor values`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val state = LocalSearchState(
            LocalSearchModel.open(problem),
            Random(0),
            Assumptions.None.withBool(0, true).withInt(0, 1),
        )
        val anchor = Sample(booleanArrayOf(false), longArrayOf(0))

        AdaptivePerturbationRestart(perturbationStrength = 0).restart(state, anchor)

        assertTrue(state.assignment.boolValue(0))
        assertEquals(1L, state.assignment.intValue(0))
    }

    @Test
    fun `anchored restarts should clear tabu tenure and preserve write activity`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.apply(Move.BoolFlip(0))
        val anchor = state.assignment.snapshot()

        AdaptivePerturbationRestart(perturbationStrength = 0).restart(state, anchor)

        assertFalse(state.tabu.isTaboo(Move.BoolFlip(0), tenure = 10))
        assertEquals(1, state.tabu.touchCount[0])
    }

    @Test
    fun `fixed cadence should trigger at the boundary`() {
        val p = FixedCadenceRestart(maxFlipsBeforeRestart = 100)
        assertEquals(false, p.shouldRestart(0))
        assertEquals(false, p.shouldRestart(99))
        assertEquals(true, p.shouldRestart(100))
        assertEquals(true, p.shouldRestart(1_000_000))
    }

    @Test
    fun `adaptive perturbation should anchor to the best then perturb`() {
        val problem = Problem(6, 0, emptyArray(), emptyList())
        val state = LocalSearchState(problem.bake(), Random(0))
        state.restart()
        for (b in 0..5) state.assignment.setBool(b, false)

        val best = Sample(bools = booleanArrayOf(true, true, true, true, true, true), ints = longArrayOf())
        val policy = AdaptivePerturbationRestart(perturbationStrength = 2)
        policy.restart(state, bestSoFar = best)

        val differences = (0..5).count { state.assignment.boolValue(it) != best.bools[it] }
        assertTrue(
            differences in 0..2,
            "perturbed assignment differs from bestSoFar in $differences positions, expected 0..2",
        )
    }

    @Test
    fun `luby cadence should emit the doubling restart sequence`() {
        val p = LubyRestart(unit = 1)
        val problem = Problem(1, 0, emptyArray(), emptyList())
        val state = LocalSearchState(problem.bake(), Random(0))
        state.restart()

        val emitted = mutableListOf<Int>()
        repeat(15) {
            var n = 1
            while (!p.shouldRestart(n)) n++
            emitted += n
            p.restart(state, bestSoFar = null)
        }

        assertEquals(listOf(1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8), emitted)
    }

    private fun round(bestCost: Double): RoundLog =
        RoundLog(proposed = 1, accepted = 1, costMean = 0.0, costVariance = 0.0, bestCost = bestCost, temperature = 1.0)

    @Test
    fun `stagnation restart should reset its counter on a strict improvement`() {
        val p = StagnationRestart(patience = 3, maxFlipsBeforeRestart = 1_000_000)
        p.observe(round(5.0))
        p.observe(round(5.0)) // flat: 1
        p.observe(round(4.0)) // improvement resets the counter
        p.observe(round(4.0)) // flat: 1
        p.observe(round(4.0)) // flat: 2
        assertFalse(p.shouldRestart(0), "an improvement must reset the no-progress counter")
    }

    @Test
    fun `stagnation restart should honour the hard flip ceiling and clear on restart`() {
        val p = StagnationRestart(patience = 100, maxFlipsBeforeRestart = 500)
        assertFalse(p.shouldRestart(499))
        assertTrue(p.shouldRestart(500), "the ceiling must force a restart even without stagnation")
        repeat(101) { p.observe(round(5.0)) } // 1 watermark round + 100 flat rounds (patience)
        assertTrue(p.shouldRestart(0), "stagnation must trigger after patience flat rounds")
        val state = LocalSearchState(Problem(1, 0, emptyArray(), emptyList()).bake(), Random(0))
        p.restart(state, bestSoFar = null)
        assertFalse(p.shouldRestart(0), "restart must clear the pending trigger")
    }

    @Test
    fun `engine should use the restart policy from the strategy schedule bundle`() {
        // The spy never restarts, so it is only queried if the engine reads the bundle's policy.
        val spy = object : RestartPolicy {
            var queried = 0
            override fun shouldRestart(stepsSinceLastRestart: Int): Boolean {
                queried++
                return false
            }
            override fun restart(state: LocalSearchState, bestSoFar: Sample?) = state.restart()
        }
        val problem = Problem(
            numBoolVars = 6,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Cardinality.exactlyOne(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Cardinality.exactlyOne(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
                Cardinality.exactlyOne(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            ),
        )
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ViolatedRepairs(sampleCount = 1))),
            schedule = ScheduleBundle(restart = spy),
            feasibleDescent = FeasibleDescent.RatchetAsConstraint,
        )
        LocalSearchSolver(problem.bake(), strategy = strategy, restartPolicy = FixedCadenceRestart(1_000_000))
            .solve(LocalSearchParams(maxFlips = 200L, randomSeed = 4L))
        assertTrue(spy.queried > 0)
    }
}
