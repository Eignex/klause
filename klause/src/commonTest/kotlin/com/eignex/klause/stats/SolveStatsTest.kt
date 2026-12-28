package com.eignex.klause.stats

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.kumulant.stat.summary.WeightedMeanResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SolveStatsTest {

    @Test
    fun `branch and bound should count objective cutoff refutations as failures`() {
        // Bounds alone never let the equality refute a cutoff at the root, so every failure is a cutoff refutation.
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            factors = arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0)),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(1L, 1L))
        val result = BacktrackSolver(problem.bake()).minimize(
            obj,
            BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax),
        )
        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(0.0, optimal.objective)
        assertTrue(optimal.stats.search.fails.sum > 0.0)
    }

    @Test
    fun `merge should add local search phase times by key`() {
        val left = SolveStats(ls = LocalSearchStats(phaseNanos = mapOf("seeding" to 7L, "selection" to 11L)))
        val right = SolveStats(ls = LocalSearchStats(phaseNanos = mapOf("preparation" to 3L, "selection" to 13L)))

        val merged = left.mergedWith(right)

        assertEquals(mapOf("preparation" to 3L, "seeding" to 7L, "selection" to 24L), merged.ls.phaseNanos)
        assertEquals(merged, SolveStats.EMPTY.mergedWith(merged))
        assertEquals(merged, merged.mergedWith(SolveStats.EMPTY))
    }

    @Test
    fun `merge should keep the lowest residual with its breakdown`() {
        val left = SolveStats(ls = LocalSearchStats(bestResidual = LocalSearchResidual(8, mapOf("Linear" to 8L))))
        val right = SolveStats(
            ls = LocalSearchStats(
                bestResidual = LocalSearchResidual(
                    3,
                    mapOf("Clause" to 3L),
                    listOf(LocalSearchResidualFactor(1, "Clause", 3, mapOf(2 to false), emptyMap())),
                ),
            ),
        )

        val merged = left.mergedWith(right)

        assertEquals(right.ls.bestResidual, merged.ls.bestResidual)
        assertEquals(right.ls.bestResidual, right.mergedWith(left).ls.bestResidual)
        assertEquals(right.ls.bestResidual, SolveStats.EMPTY.mergedWith(right).ls.bestResidual)
    }

    private fun stats(backend: String, nodes: Double, peak: Double, weights: Double, mean: Double, wallMs: Long) =
        SolveStats(
            run = RunStats(backend = backend, wallMs = wallMs),
            search = SearchStats(
                nodes = SumResult(nodes),
                peakDepth = MaxResult(peak),
                depthMean = WeightedMeanResult(totalWeights = weights, mean = mean),
            ),
        )

    @Test
    fun `merge should sum counters max peaks weight means and mix backends`() {
        val a = stats("backtrack", nodes = 10.0, peak = 4.0, weights = 10.0, mean = 2.0, wallMs = 7L)
        val b = stats("ls", nodes = 5.0, peak = 9.0, weights = 30.0, mean = 6.0, wallMs = 3L)
        val m = a.mergedWith(b)
        assertEquals(15.0, m.search.nodes.sum)
        assertEquals(9.0, m.search.peakDepth.max)
        assertEquals(40.0, m.search.depthMean.totalWeights)
        assertEquals(5.0, m.search.depthMean.mean)
        assertEquals(7L, m.run.wallMs)
        assertEquals("mixed", m.run.backend)
        assertEquals("backtrack", a.mergedWith(a).run.backend)
    }

    @Test
    fun `merge should add LP counters and keep the tightest finite root bound`() {
        val a = SolveStats(lp = LpStats(solves = SumResult(8.0), pruned = SumResult(5.0), rootBound = 12.0, ms = 4L))
        val b = SolveStats(lp = LpStats(solves = SumResult(3.0), pruned = SumResult(1.0), rootBound = 15.0, ms = 6L))
        val unbounded = SolveStats(lp = LpStats(solves = SumResult(1.0)))

        val m = a.mergedWith(b)

        assertEquals(11.0, m.lp.solves.sum)
        assertEquals(6.0, m.lp.pruned.sum)
        assertEquals(15.0, m.lp.rootBound)
        assertEquals(10L, m.lp.ms)
        assertEquals(12.0, a.mergedWith(unbounded).lp.rootBound)
    }
}
