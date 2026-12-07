package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.ProductionLpCertificationPolicy
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.SimplexSolveControl
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.certifiedTightObjectiveLowerBound
import com.eignex.klause.lp.engine.certifyLpFarkas
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpRowGenerationTest {

    @Test
    fun `delayed rows reach the full assembly bound`() {
        val model = tradeoffModel()
        val full = assertNotNull(RevisedSimplex(model).use { it.solve() })

        val outcome = assertIs<LpRowGenerationOutcome.Solved>(generation(model).solve())

        assertEquals(bound(model, full.duals), bound(model, outcome.result.duals))
    }

    @Test
    fun `a violated omitted row joins the working set and moves the point`() {
        val generation = generation(tradeoffModel())

        val outcome = assertIs<LpRowGenerationOutcome.Solved>(generation.solve())

        assertEquals(2, generation.solves)
        assertEquals(7.0, outcome.result.primal[0], 1e-9)
        assertEquals(5.0, outcome.result.primal[1], 1e-9)
    }

    @Test
    fun `a working set refutation certifies the full relaxation`() {
        val builder = LpBuilder()
        val x = builder.addVar(0, 10, cost = 1)
        val y = builder.addVar(0, 10, cost = 1)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, 1), Relation.GE, 25)
        for (rhs in 20L..23L) builder.addRow(intArrayOf(x, y), longArrayOf(1, 1), Relation.LE, rhs)
        val model = builder.build(Sense.MINIMIZE)

        val outcome = assertIs<LpRowGenerationOutcome.Infeasible>(generation(model).solve())

        assertNotNull(certifyLpFarkas(model, outcome.ray))
    }

    @Test
    fun `a working point that violates an omitted row is not optimal`() {
        val model = tradeoffModel()
        var opened = 0
        val generation = generation(model) { if (opened++ == 0) RevisedSimplex(it) else null }

        val outcome = assertIs<LpRowGenerationOutcome.Solved>(generation.solve())

        assertFalse(outcome.result.optimal)
    }

    @Test
    fun `scan work counts against the work limit`() {
        val model = tradeoffModel()

        val outcome = generation(model, workLimit = 6 * model.extent()).solve()

        assertIs<LpRowGenerationOutcome.Declined>(outcome)
    }

    @Test
    fun `working solves share the pivot limit of a full solve`() {
        val model = tradeoffModel()
        val limits = ArrayList<Int>()

        generation(model, pivotLimits = limits).solve()

        assertEquals(SimplexSolveControl.defaultPivotLimit(model.m, model.numVars).toInt(), limits.first())
        assertTrue(limits.size > 1 && limits.last() < limits.first())
    }

    @Test
    fun `an unbounded working set installs the omitted rows over open columns`() {
        val builder = LpBuilder()
        val x = builder.addFreeVar(0, null, cost = -1)
        val y = builder.addVar(0, 10)
        builder.addRow(intArrayOf(y), longArrayOf(1), Relation.GE, 1)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, -1), Relation.LE, 3)
        for (rhs in 20L..22L) builder.addRow(intArrayOf(y), longArrayOf(1), Relation.LE, rhs)
        val authority = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
        val model = assertNotNull(LpExactState(authority).ownerWorkingModel())

        val outcome = assertIs<LpRowGenerationOutcome.Solved>(generation(model).solve())

        assertTrue(outcome.result.optimal)
        assertEquals(13.0, outcome.result.primal[x], 1e-9)
    }

    @Test
    fun `a relaxation with few slack rows keeps full assembly`() {
        val model = tradeoffModel()

        val eligible = LpRowGeneration.eligibleRows(model, IntArray(model.m) { if (it < 2) it else -1 })

        assertNull(eligible)
    }

    @Test
    fun `a row heavy root bound comes from delayed rows`() {
        val sink = SolveStatsSink("row-heavy-root")
        LpEngine(tradeoffProblem(), LinearObjective(intCoefficients = longArrayOf(-2L, -1L)),
            LpParams(lpPlan = LpPlan(bounding = true)), sink).use { engine ->

            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertEquals(-19.0, bound)
            assertEquals(1L, sink.snapshot().lp.phases["ROW_GENERATION_ROOT"]?.outcomes?.get("OPTIMAL"))
        }
    }

    @Test
    fun `a root work limit that cannot fund the loop keeps full assembly`() {
        val sink = SolveStatsSink("row-heavy-root")
        val params = LpParams(lpPlan = LpPlan(bounding = true, lpWorkBudgetFraction = 0.01), solveBudgetMillis = 1L)
        val objective = LinearObjective(intCoefficients = longArrayOf(-2L, -1L))
        LpEngine(tradeoffProblem(), objective, params, sink).use { engine ->

            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertNull(sink.snapshot().lp.phases["ROW_GENERATION_ROOT"])
            assertTrue(bound <= -19.0)
        }
    }

    private fun generation(
        model: LpModel,
        workLimit: Long = 0L,
        pivotLimits: MutableList<Int> = ArrayList(),
        newSolver: (LpModel) -> LpSolver? = { RevisedSimplex(it) },
    ) = LpRowGeneration(model, assertNotNull(LpRowGeneration.eligibleRows(model, IntArray(model.m) { it })),
        ExecutionControl.Never, workLimit, pivotLimit = 0,
        { working, _, pivots ->
            pivotLimits.add(pivots)
            newSolver(working)
        },
        chargeSolve = { it.lastMetrics.workOps }, chargeWork = {})

    private fun tradeoffProblem() = Problem(0, 2, Array(2) { IntDomain(0, 10) }, TRADEOFF_ROWS.map { (a, b, rhs) ->
        Linear(longArrayOf(a.toLong(), b.toLong()), intArrayOf(0, 1), LinearOp.LE, rhs)
    }).bake()

    private fun bound(model: LpModel, duals: DoubleArray): Double? =
        certifiedTightObjectiveLowerBound(model, duals, null, ProductionLpCertificationPolicy)

    // Maximizes 2x + y over x, y in [0, 10]. The box vertex leaves x - y <= 2 satisfied, but the first working
    // optimum (10, 2) violates it; the full optimum is (7, 5).
    private fun tradeoffModel(): LpModel {
        val builder = LpBuilder()
        val x = builder.addVar(0, 10, cost = -2)
        val y = builder.addVar(0, 10, cost = -1)
        for ((a, b, rhs) in TRADEOFF_ROWS) {
            builder.addRow(intArrayOf(x, y), longArrayOf(a.toLong(), b.toLong()), Relation.LE, rhs)
        }
        return builder.build(Sense.MINIMIZE)
    }

    private companion object {
        val TRADEOFF_ROWS = listOf(
            Triple(1, 1, 12L), Triple(1, -1, 2L), Triple(1, 2, 27L),
            Triple(2, 1, 28L), Triple(1, 3, 38L), Triple(3, 1, 39L),
        )
    }
}
