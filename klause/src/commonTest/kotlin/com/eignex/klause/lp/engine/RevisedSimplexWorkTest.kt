package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RevisedSimplexWorkTest {
    @Test
    fun `a tight work allowance should leave the logical opening usable`() {
        val model = LpBuilder().apply {
            val fixed = addVar(0L, 0L)
            addVar(0L, 1L, cost = 1L)
            repeat(8) { addRow(intArrayOf(fixed), longArrayOf(1L), Relation.LE, 0L) }
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        RevisedSimplex(model, pricing = LpPricingOptions(crashViolatedLogicals = true)).use { solver ->
            assertNotNull(solver.prepareLogicals(ExecutionControl.Never))

            val result = solver.resolveBounds(LpFloatAllowance(work = 16L, iterations = 100))

            assertTrue(assertNotNull(result).optimal)
        }
    }

    @Test
    fun `a refused factor build should retain backend work without installed entries`() {
        RevisedSimplex(coverModel(), pricing = LpPricingOptions(basisEntryLimit = 1L)).use { solver ->
            val result = solver.solve()

            assertNull(result)
            assertTrue(solver.lastMetrics.basisBuildDeclines > 0L)
            assertTrue(solver.lastMetrics.basisBuildWork > 0L)
            assertEquals(0L, solver.lastMetrics.factorEntriesBuilt)
        }
    }

    @Test
    fun `a successful numerical solve should report installed backend entries`() {
        RevisedSimplex(coverModel()).use { solver ->
            assertNotNull(solver.solve())

            assertTrue(solver.lastMetrics.factorEntriesBuilt > 0L)
            assertTrue(solver.lastMetrics.basisBuildWork > 0L)
            assertEquals(0L, solver.lastMetrics.basisBuildUnmeasured)
        }
    }

    @Test
    fun `repair should use the retained invocation allowance and charge its completed overrun`() {
        var factorCalls = 0
        var repairAllowance: Long? = null
        val retainedLimit = 1000L
        RevisedSimplex(
            coverModel(),
            workLimit = 100000,
            basisSolverFactory = hookedBasisSolvers(
                onRefactorize = {
                    factorCalls++
                    false
                },
                onRepair = { control, _ ->
                    repairAllowance = control.maxWork
                    control.charge(assertNotNull(control.maxWork) + 7)
                    null
                },
            ),
        ).use { solver ->
            val result = solver.resolveBounds(LpFloatAllowance(retainedLimit, 100))

            assertNull(result)
            assertTrue(assertNotNull(repairAllowance) in 1 until retainedLimit)
            assertEquals(retainedLimit + 7, solver.lastWorkOps)
            assertEquals(1, factorCalls)
        }
    }

    @Test
    fun `a work budget should stop the solve and still bound below`() {
        val full = RevisedSimplex(coverModel())
        val fullResult = assertNotNull(full.solve(null))
        assertTrue(full.lastWorkOps > 2L, "fixture must cost enough work to halve")

        val capped = RevisedSimplex(coverModel(), workLimit = full.lastWorkOps / 2)
        val cappedResult = assertNotNull(capped.solve(null))

        assertFalse(cappedResult.optimal)
        assertTrue(
            cappedResult.objective <= fullResult.objective + 1e-9,
            "a dual-feasible iterate bounds below: ${cappedResult.objective} vs ${fullResult.objective}",
        )
    }

    @Test
    fun `measuring degeneracy for the budget should not charge the budget`() {
        val plain = RevisedSimplex(coverModel())
        assertNotNull(plain.solve(null))

        val tracking = RevisedSimplex(coverModel(), trackDegeneracy = true)
        assertNotNull(tracking.solve(null))

        assertEquals(plain.lastWorkOps, tracking.lastWorkOps)
    }

    @Test
    fun `replays should charge deterministic work for the same pivot trace`() {
        val trace = replayTrace()

        assertEquals(trace, replayTrace())
        assertEquals(BackendContingencies(0, 0, 0, 0), trace.backendContingencies)
        assertTrue(trace.operations.pivots >= 2)
        assertTrue(trace.operations.updateLimitRefactorizations > 0)
        assertTrue(trace.workOps > 0L)
    }

    @Test
    fun `hypersparse pivots should charge proportional to support rather than dense basis times updates`() {
        // 80 independent 2-variable blocks (m = 80, nnzB ~ 160): each pivot touches only a 1-row block.
        val blocks = 80
        val model = LpBuilder().apply {
            for (b in 0 until blocks) {
                val x = addVar(0L, 10L, cost = 1L)
                val y = addVar(0L, 10L, cost = 2L)
                addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.GE, 3L)
            }
        }.build(Sense.MINIMIZE)
        RevisedSimplex(model).use { solver ->
            solver.enableProgressTrace(profile = true)
            val result = assertNotNull(solver.solve())
            assertTrue(result.optimal)
            val trace = assertNotNull(solver.progressTrace)
            val pivotBtrans = trace.basisSolves[SimplexBasisOperation.PIVOTAL_BTRAN] ?: 0
            val pivotBtranWork = trace.basisWork[SimplexBasisOperation.PIVOTAL_BTRAN] ?: 0L
            assertTrue(pivotBtrans >= blocks / 2)
            // Dense worst-case would charge >= nnzB + updateCount * m (~1600+ ops/BTRAN).
            val avgBtranWork = pivotBtranWork / maxOf(1, pivotBtrans)
            assertTrue(avgBtranWork < 80L, "expected hypersparse per-BTRAN work < 80, got $avgBtranWork")
        }
    }

    private fun replayTrace(): WorkTrace {
        val model = pivotingModel()
        val solver = RevisedSimplex(model, refactorUpdateLimit = 1)
        val result = solver.use { assertNotNull(it.solve()) }
        assertTrue(result.optimal)
        val x = result.primal
        assertTrue(x.all { it >= -1e-9 && it <= 10.0 + 1e-9 })
        assertTrue(x[0] + x[1] >= 3.0 - 1e-9)
        assertTrue(x[1] + x[2] >= 4.0 - 1e-9)
        assertTrue(x[2] + x[3] >= 5.0 - 1e-9)
        assertTrue(x[0] + x[3] >= 2.0 - 1e-9)
        assertEquals(8.0, x.sum(), 1e-9)
        assertEquals(8L, integerDualLowerBoundCeil(model, result.duals))
        val metrics = solver.lastMetrics
        return WorkTrace(
            metrics.prescribedOperations(),
            metrics.backendContingencies(),
            metrics.workOps,
            result.basis.state(),
            observedPivotTrace(metrics.pivots),
        )
    }

    private fun observedPivotTrace(pivots: Int): List<BasisState> = (1..pivots).map { limit ->
        val solver = RevisedSimplex(
            pivotingModel(),
            refactorUpdateLimit = 1,
            iterationLimit = limit,
        )
        val result = solver.use { assertNotNull(it.solve()) }
        assertEquals(limit, result.pivots)
        result.basis.state()
    }

    private fun Basis.state() = BasisState(basicVars.toList(), status.toList())

    private fun pivotingModel(): LpModel = LpBuilder().apply {
        val x1 = addVar(0L, 10L, cost = 1L)
        val x2 = addVar(0L, 10L, cost = 1L)
        val x3 = addVar(0L, 10L, cost = 1L)
        val x4 = addVar(0L, 10L, cost = 1L)
        addRow(intArrayOf(x1, x2), longArrayOf(1L, 1L), Relation.GE, 3L)
        addRow(intArrayOf(x2, x3), longArrayOf(1L, 1L), Relation.GE, 4L)
        addRow(intArrayOf(x3, x4), longArrayOf(1L, 1L), Relation.GE, 5L)
        addRow(intArrayOf(x1, x4), longArrayOf(1L, 1L), Relation.GE, 2L)
    }.build(Sense.MINIMIZE)

    private fun LpSolveMetrics.prescribedOperations() = PrescribedOperations(
        pivots,
        initialRefactorizations,
        warmStartRefactorizations,
        updateLimitRefactorizations,
        reconcileRecoveryRefactorizations,
        primalRefactorizations,
    )

    private fun LpSolveMetrics.backendContingencies() = BackendContingencies(
        singularRefactorizations,
        smallPivotBails,
        singularRecoveryRefactorizations,
        backendRequestedRefactorizations,
    )

    private data class PrescribedOperations(
        val pivots: Int,
        val initialRefactorizations: Int,
        val warmStartRefactorizations: Int,
        val updateLimitRefactorizations: Int,
        val reconcileRecoveryRefactorizations: Int,
        val primalRefactorizations: Int,
    )

    private data class BackendContingencies(
        val singularRefactorizations: Int,
        val smallPivotBails: Int,
        val singularRecoveryRefactorizations: Int,
        val backendRequestedRefactorizations: Int,
    )

    private data class WorkTrace(
        val operations: PrescribedOperations,
        val backendContingencies: BackendContingencies,
        val workOps: Long,
        val finalBasis: BasisState,
        val pivotTrace: List<BasisState>,
    )

    private data class BasisState(val basicVars: List<Int>, val status: List<VarStatus>)
}
