package com.eignex.klause.stats

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.compile.compile
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.allDifferent
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.kumulant.stat.summary.WeightedMeanResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SolveStatsTest {

    private class Queens6 : VariableSchema() {
        val q0 by intVar(0, 5)
        val q1 by intVar(0, 5)
        val q2 by intVar(0, 5)
        val q3 by intVar(0, 5)
        val q4 by intVar(0, 5)
        val q5 by intVar(0, 5)

        val rows by constraint { allDifferent(q0, q1, q2, q3, q4, q5) }
    }

    @Test
    fun `backtrack solve should populate node and depth stats`() {
        val schema = Queens6()
        val compiled = schema.compile()
        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L))
        assertTrue(result is SolveResult.Sat)
        val stats = result.stats
        assertEquals("backtrack", stats.run.backend)
        assertTrue(stats.search.nodes.sum > 0.0)
        assertTrue(stats.search.peakDepth.max >= 1.0)
        assertTrue(stats.search.depthMean.totalWeights >= 1.0)
    }

    // Pairwise != instead of AllDifferent, so refuting it needs branching.
    private fun pigeonhole(n: Int): Problem {
        val factors = buildList {
            for (i in 0 until n) {
                for (j in i + 1 until n) {
                    add(Linear(intArrayOf(1, -1), intArrayOf(i, j), LinearOp.NE, 0))
                }
            }
        }
        return Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0, (n - 2).toLong()) },
            factors = factors.toTypedArray(),
        )
    }

    @Test
    fun `backtrack should count failures while proving unsat`() {
        val result = BacktrackSolver(pigeonhole(4).bake()).solve(BacktrackParams(randomSeed = 0L))
        assertIs<SolveResult.Unsat>(result)
        assertTrue(result.stats.search.fails.sum > 0.0)
    }

    @Test
    fun `branch and bound should count failures while proving optimality`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 3) },
            factors = arrayOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 4),
                Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 4),
                Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 4),
            ),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L))
        val result = BacktrackSolver(problem.bake()).minimize(
            obj,
            BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax),
        )
        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(6.0, optimal.objective)
        assertTrue(optimal.stats.search.fails.sum > 0.0)
    }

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

    @Test
    fun `snapshots combine live LP observations and presolve contributions`() {
        val prepared = listOf(null, LpStats(), LpStats(rootPasses = SumResult(2.0),
            solves = SumResult(3.0), phases = mapOf("PRESOLVE" to
                LpPhaseStats(calls = 1L, outcomes = mapOf("ACCEPTED" to 1L)))))
        for (presolveLp in prepared) {
            val sink = SolveStatsSink("backtrack")
            repeat(2) { sink.lp.observeSolve() }
            sink.lp.observeDirectionalBranch("PASSIVE_VARIABLE_COMMITTED")
            sink.lp.observeTemplateUse(rows = 2, bounds = 3, exactBounds = 1)
            sink.presolve = presolveLp?.let { PresolveStats(lpStats = it) }
            val expected = sink.lp.snapshot().mergedWith(presolveLp ?: LpStats())

            val observed = sink.snapshot().lp

            assertEquals(expected, observed)
        }
    }
}
