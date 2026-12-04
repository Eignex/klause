package com.eignex.klause.backtrack

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ResumableMinimizeDirectionalTest : RuntimeInitializedTest() {
    @Test
    fun `finite search consumes both directional gains across cooperative slices`() {
        val problem = coveringTriangles(4)
        val params = BacktrackParams(
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
            randomSeed = 3L,
            maxDecisions = 1000L,
            lpPlan = LpPlan(bounding = true, rootBudgetMillis = 0L, rootCutHarvest = false,
                boundMaxOpsPerNode = 0L),
            lpDirectionalGains = true,
            componentFactory = {
                listOf(object : SearchComponent {
                    override fun check(context: SearchContext): ComponentCheck = ComponentCheck.Infeasible()
                })
            },
        )

        val objective = LinearObjective(intCoefficients = LongArray(problem.numIntVars) { 1L })
        ResumableMinimize(BacktrackSolver(problem), objective, params).use { search ->
            var slices = 0
            while (slices < 128 && !search.isDone &&
                (search.stats.lp.phases["DIRECTIONAL_BRANCH_NODE"]?.outcomes?.get("CONSUMED") ?: 0L) == 0L
            ) {
                slices++
                search.runSlice(ExecutionControl.Never, 1000L, 64L) {}
            }

            val observations = search.stats.lp.phases.getValue("DIRECTIONAL_BRANCH_NODE").outcomes
            val diagnostic = "$observations; solves=${search.stats.lp.solves.sum}"
            assertTrue(slices > 1, diagnostic)
            assertTrue((observations["DOWN"] ?: 0L) >= 2L, diagnostic)
            assertTrue((observations["UP"] ?: 0L) >= 2L, diagnostic)
            assertTrue((observations["CONSUMED"] ?: 0L) > 0L, diagnostic)
        }
    }

    @Test
    fun `endpoint prices observe node optima with automatically resolved bounding`() {
        val problem = coveringTriangles(4)
        val objective = LinearObjective(intCoefficients = LongArray(problem.numIntVars) { 1L })
        val params = BacktrackParams(
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
            lpConfig = LpConfig(),
            lpPlan = LpPlan(rootBudgetMillis = 0L, rootCutHarvest = false, boundMaxOpsPerNode = 0L),
        )
        val solver = BacktrackSolver(problem, LpSolveContext.Production, nativeProjection = null,
            mixedIntegerBlockFastPath = false, lpEndpointPriceOrder = true)

        ResumableMinimize(solver, objective, params).use { search ->
            search.runSlice(ExecutionControl.Never, 10_000L, 256L) {}

            val outcomes = search.stats.lp.phases["DIRECTIONAL_BRANCH_NODE"]?.outcomes.orEmpty()
            val observed = (outcomes["ENDPOINT_PRICE_LIVE_BASIS"] ?: 0L) +
                (outcomes["ENDPOINT_PRICE_NO_LIVE_BASIS"] ?: 0L)
            assertTrue(observed > 0L, "$outcomes; solves=${search.stats.lp.solves.sum}")
        }
    }

    @Test
    fun `assumption reseeding clears the finite lp history scope`() {
        val problem = Problem(2, 0, emptyArray(), arrayOf<Factor>(
            Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, true)), min = 1, max = 2),
        )).bake()
        val params = BacktrackParams(randomSeed = 3L, lpDirectionalGains = true,
            lpPlan = LpPlan(bounding = true, rootBudgetMillis = 0L, rootCutHarvest = false))
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 1L))
        ResumableMinimize(BacktrackSolver(problem), objective, params, rebindable = true).use { search ->
            assertNotNull(search.runSlice(ExecutionControl.Never, 1000L, 1000L) {})
            val before = search.stats.lp.phases.getValue("DIRECTIONAL_BRANCH_NODE").outcomes["RESET"] ?: 0L

            search.rebind(Assumptions.None.withBool(0, false), 1000L)

            val after = search.stats.lp.phases.getValue("DIRECTIONAL_BRANCH_NODE").outcomes.getValue("RESET")
            assertEquals(before + 1L, after)
        }
    }

    private fun coveringTriangles(blocks: Int) = Problem(
        0,
        blocks * 3,
        Array(blocks * 3) { IntDomain(0, 1) },
        Array<Factor>(blocks * 3) { vertex ->
            val next = vertex / 3 * 3 + (vertex + 1) % 3
            Linear(longArrayOf(1L, 1L), intArrayOf(vertex, next), LinearOp.GE, 1L)
        },
    ).bake()
}
