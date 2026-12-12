package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.SimplexSolveControl
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.lpHarvestReporting
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStatsSink
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.test.fail

class IndependentRootLpTest {
    @Test
    fun `a numerical root reconstructs the point and additive objective of independent blocks`() {
        val variables = 49
        val source = Problem(0, variables, Array(variables) { IntDomain(2, 6) }, covers(5)).bake()
        val objective = LinearObjective(intCoefficients = LongArray(variables) { if (it == 48) -2L else 1L },
            constant = 11L)
        val sink = SolveStatsSink("independent-root")
        val params = LpParams(lpPlan = LpPlan(bounding = true, probe = true, boundAdaptiveWork = false))
        val context = LpSolveContext(
            numericalDeductions = true,
            certificationPolicy = LpCertificationPolicy { _, _ ->
                fail("Numerical root requested exact certification")
            },
        )

        LpEngine(source, objective, params, sink, context).use { engine ->
            val lower = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertEquals(119.0, lower, 1e-8)
            val guidance = assertNotNull(engine.rootRoundingWarmStart)
            val point = assertNotNull(guidance.primal)
            for (variable in 0 until variables) {
                val expected = if (variable == 48) 6.0 else 2.5
                assertEquals(expected, point[guidance.relaxation.intColOf[variable]], 1e-8)
            }
        }
        assertEquals(1L, sink.snapshot().lp.phases["INDEPENDENT_ROOT_QUERY_ROOT"]?.outcomes?.get("SEARCH_OPTIMAL"))
    }

    @Test
    fun `exact harvest raises a scaled objective variable from the component bound`() {
        val total = 49
        val domains = Array(total + 1) { if (it == total) IntDomain(0, 400) else IntDomain(0, 1) }
        val cycle = List(4) { edge ->
            Linear(longArrayOf(1, 1), intArrayOf(45 + edge, 45 + (edge + 1) % 4), LinearOp.GE, 1)
        }
        val coupling = Linear(longArrayOf(-100, -100, -100, -100, 1), intArrayOf(45, 46, 47, 48, total),
            LinearOp.GE, 0)
        val source = Problem(0, domains.size, domains, covers(1, blocks = 15) + cycle + coupling).bake()
        val objective = LinearObjective(intCoefficients = LongArray(domains.size) { if (it == total) 2L else 0L },
            constant = 11L)
        val budget = PresolveBudget(10_000_000L)
        val plan = LpPlan(bounding = true, objectiveShaving = true, boundAdaptiveWork = false)

        val result = lpHarvestReporting(source, objective, plan, cancellation = budget.slice(budget.allowance))

        assertEquals(200L, result.problem.finiteIntDomain(total).min)
    }

    @Test
    fun `a bound probe cannot supply the harvest objective floor after a skipped root query`() {
        val x = 0
        val y = 49
        val domains = Array(y + 1) { if (it == y) IntDomain(0, 300) else IntDomain(0, 1) }
        val coupling = Linear(longArrayOf(100, 1), intArrayOf(x, y), LinearOp.GE, 100)
        val problem = Problem(0, domains.size, domains, covers(1) + coupling).bake()
        val objective = LinearObjective(intCoefficients = LongArray(y + 1) { if (it == y) 1L else 0L })
        val budget = PresolveBudget(10_000_000L)
        val token = budget.slice(budget.allowance)
        val plan = LpPlan(bounding = true, variableShaving = true, objectiveShaving = true, boundEvery = 2,
            boundAdaptiveWork = false)

        LpEngine(problem, objective, LpParams(lpPlan = plan, cancellation = token),
            SolveStatsSink("harvest-bound-scope"), eagerSourcePreparation = true).use { engine ->
            assertFalse(engine.rootInfeasible(token))
            val probe = PropagationSession(problem)
            probe.implyIntAtMost(x, 0)
            assertFalse(engine.pruneNode(probe, Double.POSITIVE_INFINITY, -1, true))

            assertNull(engine.shaveObjectiveLb(y, true, token))
        }
    }

    @Test
    fun `a declined component certificate debits the ordinary harvest solve`() {
        val variables = 48
        val problem = Problem(0, variables, Array(variables) { IntDomain(2, 6) }, covers(5)).bake()
        val objective = LinearObjective(intCoefficients = LongArray(variables) { 1L })
        val budget = PresolveBudget(10_000_000L)
        val token = budget.slice(budget.allowance)
        val params = LpParams(lpPlan = LpPlan(bounding = true, boundAdaptiveWork = false),
            cancellation = token, solveBudgetMillis = 1_000L)
        val sink = SolveStatsSink("harvest-fallback-allowance")
        var fallbackWork = 0L
        var fallbackPivots = 0L
        var parentPivotLimit = 0L
        val context = LpSolveContext(
            reconstructionLimits = ReconstructionLimits(maxWork = 0L),
            onQuery = { query ->
                fallbackWork = query.workLimit
                fallbackPivots = query.iterationLimit.toLong()
                parentPivotLimit = SimplexSolveControl.defaultPivotLimit(query.model.m, query.model.numVars)
            },
        )

        LpEngine(problem, objective, params, sink, context, eagerSourcePreparation = true).use { engine ->
            val totalWork = engine.nodeWorkBudget()
            assertFalse(engine.rootInfeasible(token))

            val phase = assertNotNull(sink.snapshot().lp.phases["INDEPENDENT_ROOT_QUERY_ROOT"])
            assertEquals(1L, phase.outcomes["HARVEST_CHECK_DECLINED"])
            assertTrue(fallbackWork in 1L..(totalWork - phase.work))
            assertTrue(phase.pivots > 0L)
            assertEquals(parentPivotLimit, fallbackPivots + phase.pivots)
        }
    }

    private fun covers(rhs: Long, blocks: Int = 16): List<Linear> = List(3 * blocks) { row ->
        val start = row / 3 * 3
        val first = start + row % 3
        val second = start + (row + 1) % 3
        Linear(longArrayOf(1, 1), intArrayOf(first, second), LinearOp.GE, rhs)
    }
}
