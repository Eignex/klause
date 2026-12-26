package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CoreRefinementTest {
    @Test
    fun `refinement removes an unrelated pin by a joint refutation`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(1, 3)))).bake()
        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never) {}

        assertContentEquals(literals.copyOfRange(1, 3), refined)
    }

    @Test
    fun `refinement retains transitive premises of propagated assumptions`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true))),
        )).bake()
        val literals = intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never) {}

        assertContentEquals(intArrayOf(literals[0], literals[2]), refined)
    }

    @Test
    fun `refinement checks every trial under caller conditions`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true)))).bake()
        val literals = intArrayOf(Lit.make(1, true), Lit.make(2, true))

        val refined = CoreRefinement.refine(problem, literals, Assumptions(bools = mapOf(0 to false)),
            ExecutionControl.Never) {}

        assertContentEquals(intArrayOf(literals[1]), refined)
    }

    @Test
    fun `interruption before a verified shrink retains the certified input core`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(1, 3)))).bake()
        var probes = 0

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl { probes >= 1 },
            onProbe = { probes++ }) {}

        assertContentEquals(literals, refined)
    }

    @Test
    fun `interruption after a verified shrink retains the reduced core`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(1, 3)))).bake()
        var probes = 0

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl { probes >= 2 },
            onProbe = { probes++ }) {}

        assertContentEquals(literals.copyOfRange(1, 3), refined)
    }

    @Test
    fun `work limit after a verified shrink retains the reduced core`() {
        val literals = IntArray(4) { Lit.make(it, true) }
        val problem = Problem(4, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(2, 4)))).bake()
        var firstProbeWork = 0L
        CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never,
            candidates = intArrayOf(literals[0])) { firstProbeWork += it }
        var probes = 0

        val refined = CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never,
            workLimit = firstProbeWork + 1L, onProbe = { probes++ }) {}

        assertEquals(1, probes)
        assertContentEquals(literals.copyOfRange(1, 4), refined)
    }

    @Test
    fun `refinement charges only the scan when construction cannot be funded`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(literals.copyOfRange(1, 3)))).bake()
        var work = 0L

        CoreRefinement.refine(problem, literals, Assumptions.None, ExecutionControl.Never, workLimit = 7L) {
            work += it
        }

        assertEquals(1L, work)
    }

    @Test
    fun `oll probes a seed refuted by a caller integer pin`() {
        val problem = Problem(3, 1, arrayOf(IntDomain(0, 2)), arrayOf(
            Linear.reified(Lit.make(2, true), longArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
        )).bake()
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(ints = mapOf(0 to 1L)))
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(1, 100, 100)), params,
            LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(100.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(1, search.stats.coreGuided.largestCore)
        assertEquals(2L, search.stats.search.learning["corePropagationPremisesRemoved"])
    }

    @Test
    fun `oll consumes a smaller weighted core`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true)))).bake()
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(1, 100, 100)),
            BacktrackParams(randomSeed = 0L), LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(100.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(2, search.stats.coreGuided.largestCore)
        assertEquals(1L, search.stats.coreGuided.cores)
    }

    @Test
    fun `oll consumes a smaller uniform seed core after propagation conflicts`() {
        val problem = Problem(4, 0, emptyArray(), Array(2) { sign ->
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, sign == 0)))
        }).bake()
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(7, 7, 7)), BacktrackParams(randomSeed = 0L),
            LpSolveContext.Production)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(7.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(2, search.stats.coreGuided.largestCore)
        assertEquals(
            1L,
            search.stats.search.learning["coreSeedPremisesRemoved"]
                ?: search.stats.search.learning["corePropagationPremisesRemoved"],
        )
    }

    @Test
    fun `oll consumes a smaller core from a tree refutation`() {
        val problem = treeConflict().bake()
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(1, 100, 100)),
            BacktrackParams(randomSeed = 0L),
            LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(100.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(2, search.stats.coreGuided.largestCore)
        assertTrue(search.stats.search.nodes.sum > 0)
        assertEquals(1L, search.stats.search.learning["coreTreePremisesRemoved"])
    }

    private fun treeConflict(): Problem = Problem(5, 0, emptyArray(), Array(4) { signs ->
        Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true),
            Lit.make(3, signs and 1 == 0), Lit.make(4, signs and 2 == 0)))
    })

    @Test
    fun `caller pins remain attached to projected cores`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true)))).bake()
        val search = CoreGuidedSearch(problem, LinearObjective(longArrayOf(0, 1, 1)),
            BacktrackParams(
                randomSeed = 0L,
                assumptions = Assumptions(bools = mapOf(0 to false)),
            ), LpSolveContext.Production,
            coreRefinement = CoreRefinementMode.REASONS)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }
}
