package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import kotlin.math.abs
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DualSimplexPhaseSmallPivotTest {

    @Test
    fun `unconfirmed cancellation noise on a free column should not block numerical dual infeasibility`() {
        val model = infeasibleFreeParallelRowsModel()
        var injectedOnFreshBasis = false

        perturbedSimplex(
            model,
            onBtran = { dense, updates ->
                cancels(dense).also { hit ->
                    if (hit) {
                        dense[1] += 1e-15
                        if (updates == 0) injectedOnFreshBasis = true
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertTrue(injectedOnFreshBasis)
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertNotNull(solver.infeasibleRay)
        }
    }

    @Test
    fun `genuine near-cancelling free-column pivot should still decline numerical dual infeasibility`() {
        for (delta in listOf(1e-8, 1e-14, 2.0.pow(-50))) {
            val model = LpBuilder().apply {
                val x = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
                val y = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
                addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 1.0)
                addRealRow(intArrayOf(x, y), doubleArrayOf(1.0 + delta, 1.0), Relation.EQ, 2.0)
            }.build(Sense.MINIMIZE)

            val result = solveAndCertify(
                model,
                context = LpSolveContext.finite(numerical = true),
                floatAccept = { true },
                acceptFloatInfeasibility = true,
            )

            assertEquals(LpVerdict.INDETERMINATE, result.verdict)
            assertNull(result.floatInfeasibility)
        }
    }

    @Test
    fun `genuine small slack pivot below btran noise floor should still decline numerical dual infeasibility`() {
        val model = LpBuilder().apply {
            val x = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
            val z = addRealVar(0.0, Double.POSITIVE_INFINITY, cost = 0.0)
            addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 2.0)
            addRealRow(intArrayOf(x, z), doubleArrayOf(5e-16, 1e-6), Relation.EQ, 1.0)
            addRealRow(intArrayOf(z), doubleArrayOf(1.0), Relation.LE, 10.0)
        }.build(Sense.MINIMIZE)

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { solver ->
            assertNull(solver.solve())
            assertNull(solver.infeasibleRay)
            assertTrue(solver.lastTermination != LpFloatTermination.INFEASIBLE_CANDIDATE)
        }
    }

    @Test
    fun `matching btran and ftran lu backward error should refine to zero and not block infeasibility`() {
        val model = infeasibleFreeParallelRowsWithInequalitySlackModel()
        var injectedBtran = false
        var injectedFtran = false

        perturbedSimplex(
            model,
            onBtran = { dense, updates ->
                isolatesSlack(dense).also { hit ->
                    if (hit) {
                        dense[2] = -5e-11
                        if (updates == 0) injectedBtran = true
                    }
                }
            },
            onFtran = { dense, unit, updates ->
                (unit == 2 && injectedBtran && updates == 0).also { hit ->
                    if (hit) {
                        dense[1] = -5e-11
                        injectedFtran = true
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertTrue(injectedBtran)
            assertTrue(injectedFtran)
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertNotNull(solver.infeasibleRay)
        }
    }

    @Test
    fun `large independent ftran discrepancy on a near-cancelling column should decline infeasibility`() {
        val model = infeasibleFreeParallelRowsModel()
        var injectedFreshBtran = false
        var injectedFtran = false

        perturbedSimplex(
            model,
            onBtran = { dense, updates ->
                cancels(dense).also { hit ->
                    if (hit) {
                        dense[1] += 1e-15
                        if (updates == 0) injectedFreshBtran = true
                    }
                }
            },
            onFtran = { dense, _, updates ->
                (injectedFreshBtran && updates == 0).also { hit ->
                    if (hit) {
                        dense[0] = -1e-5
                        dense[1] = -1e-5
                        injectedFtran = true
                        injectedFreshBtran = false
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertTrue(injectedFtran)
            assertNull(solver.infeasibleRay)
            assertTrue(solver.lastTermination != LpFloatTermination.INFEASIBLE_CANDIDATE)
        }
    }

    @Test
    fun `updated basis small pivot drift should recover via refactorization before failing`() {
        val model = infeasibleFreeParallelRowsModel()
        var drifted = false

        perturbedSimplex(
            model,
            onBtran = { dense, updates ->
                (updates > 0 && cancels(dense)).also { hit ->
                    if (hit) {
                        dense[1] += 1e-9
                        drifted = true
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertTrue(drifted)
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertNotNull(solver.infeasibleRay)
        }
    }

    @Test
    fun `repeated updated basis small pivot drift should recover on each pivot`() {
        val model = LpBuilder().apply {
            val w1 = addRealVar(0.0, 10.0, cost = 0.0)
            val y1 = addRealVar(0.0, 10.0, cost = 1e9)
            val z1 = addRealVar(0.0, 10.0, cost = 1e-8)
            val w2 = addRealVar(0.0, 10.0, cost = 0.0)
            val y2 = addRealVar(0.0, 10.0, cost = 1e9)
            val z2 = addRealVar(0.0, 10.0, cost = 1e-8)
            addRealRow(intArrayOf(w1, z1), doubleArrayOf(1.0, 1.0), Relation.EQ, 2.0)
            addRealRow(intArrayOf(w1, y1, z1), doubleArrayOf(0.5, 0.5, 0.5), Relation.GE, 1.5)
            addRealRow(intArrayOf(w2, z2), doubleArrayOf(1.0, 1.0), Relation.EQ, 2.0)
            addRealRow(intArrayOf(w2, y2, z2), doubleArrayOf(0.5, 0.5, 0.5), Relation.GE, 1.5)
        }.build(Sense.MINIMIZE)
        var driftHits = 0

        perturbedSimplex(
            model,
            onBtran = { dense, updates ->
                val first = abs(dense[0] - 0.5) < 1e-6 && abs(dense[1] - 1.0) < 1e-6
                val second = abs(dense[2] - 0.5) < 1e-6 && abs(dense[3] - 1.0) < 1e-6
                (updates > 0 && (first || second)).also { hit ->
                    if (hit) {
                        if (first) dense[1] += 1e-9 else dense[3] += 1e-9
                        driftHits++
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())
            assertTrue(driftHits >= 2)
            assertTrue(result.optimal)
            assertEquals(2e9, result.objective, 2.0)
        }
    }

    @Test
    fun `dual infeasible small pivot blocking a zero step should repair pricing and reach optimum`() {
        val model = LpBuilder().apply {
            val x1 = addRealVar(0.0, 10.0, cost = 2.0)
            val y = addRealVar(0.0, 10.0, cost = 2.0)
            val x2 = addRealVar(0.0, 10.0, cost = 2.0001)
            addRealRow(intArrayOf(x1, y, x2), doubleArrayOf(1.0, 1.0, 1.0), Relation.GE, 5.0)
            addRealRow(intArrayOf(x2, y), doubleArrayOf(1.0, 5e-8), Relation.GE, 1.0)
        }.build(Sense.MINIMIZE)
        var injectedHits = 0

        perturbedSimplex(
            model,
            refactorUpdateLimit = 1,
            onBtran = { dense, updates ->
                (injectedHits < 3 && updates == 0 && abs(dense[0] + 2.0) < 1e-9 && dense[1] == 0.0).also { hit ->
                    if (hit) {
                        dense[0] = -2.0001
                        injectedHits++
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())
            assertEquals(3, injectedHits)
            assertTrue(result.optimal)
            assertEquals(10.0001, result.objective, 1e-5)
        }
    }

    @Test
    fun `slack btran noise below negligible dual floor should not block numerical dual infeasibility`() {
        val model = infeasibleFreeParallelRowsWithInequalitySlackModel()
        var injectedOnFreshBasis = false

        perturbedSimplex(
            model,
            onBtran = { dense, updates ->
                isolatesSlack(dense).also { hit ->
                    if (hit) {
                        dense[2] = -5e-11
                        if (updates == 0) injectedOnFreshBasis = true
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertTrue(injectedOnFreshBasis)
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertNotNull(solver.infeasibleRay)
        }
    }

    @Test
    fun `slack btran noise with large ftran discrepancy should decline numerical dual infeasibility`() {
        val model = infeasibleFreeParallelRowsWithInequalitySlackModel()
        var injectedFreshBtran = false
        var injectedFtran = false

        perturbedSimplex(
            model,
            onBtran = { dense, updates ->
                isolatesSlack(dense).also { hit ->
                    if (hit) {
                        dense[2] = -5e-11
                        if (updates == 0) injectedFreshBtran = true
                    }
                }
            },
            onFtran = { dense, _, updates ->
                (injectedFreshBtran && updates == 0).also { hit ->
                    if (hit) {
                        dense[0] = -1e-5
                        dense[1] = -1e-5
                        injectedFtran = true
                        injectedFreshBtran = false
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertTrue(injectedFtran)
            assertNull(solver.infeasibleRay)
            assertTrue(solver.lastTermination != LpFloatTermination.INFEASIBLE_CANDIDATE)
        }
    }

    @Test
    fun `unconfirmed cancellation noise blocking a dual step should recover on fresh factors`() {
        val model = LpBuilder().apply {
            val w = addRealVar(0.0, 10.0, cost = 0.0)
            val y = addRealVar(0.0, 10.0, cost = 1e9)
            val z = addRealVar(0.0, 10.0, cost = 1e-8)
            addRealRow(intArrayOf(w, z), doubleArrayOf(1.0, 1.0), Relation.EQ, 2.0)
            addRealRow(intArrayOf(w, y, z), doubleArrayOf(0.5, 0.5, 0.5), Relation.GE, 1.5)
        }.build(Sense.MINIMIZE)
        var injectedOnFreshBasis = false

        perturbedSimplex(
            model,
            onBtran = { dense, updates ->
                (abs(dense[0] - 0.5) < 1e-6 && abs(dense[1] - 1.0) < 1e-6).also { hit ->
                    if (hit) {
                        dense[1] += 1e-15
                        if (updates == 0) injectedOnFreshBasis = true
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())
            assertTrue(injectedOnFreshBasis)
            assertTrue(result.optimal)
            assertEquals(1e9, result.objective, 1.0)
            assertEquals(1.0, result.primal[1], 1e-7)
        }
    }

    @Test
    fun `work limited dual solve with withheld bound should retain factors for warm start`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, 10.0, cost = 1.0)
            val y = addRealVar(0.0, 10.0, cost = 0.0)
            val z = addRealVar(0.0, 10.0, cost = 2.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1e-8), Relation.GE, 5.0)
            addRealRow(intArrayOf(z), doubleArrayOf(1.0), Relation.GE, 1.0)
        }.build(Sense.MINIMIZE).authorityWorkingModel()

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { solver ->
            val stopped = solver.withFloatAllowance(LpFloatAllowance(work = 0L, iterations = 1)) {
                solver.solve()
            }
            assertNull(stopped)
            assertEquals(LpFloatTermination.PIVOTS, solver.lastTermination)
            assertTrue(solver.hasRetainedFactors)

            val resumed = assertNotNull(solver.resolveBounds())
            assertTrue(resumed.optimal)
            assertTrue(solver.lastWarmStarted)
            assertEquals(0, solver.lastMetrics.initialRefactorizations)
            assertFalse(resumed.objective.isNaN())
            assertEquals(7.0, resumed.objective, 1e-6)
        }
    }

    @Test
    fun `safe dual step past a small pivot should still publish stopped bound`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, 10.0, cost = 1.0)
            val y = addRealVar(0.0, 10.0, cost = 10.0)
            val z = addRealVar(0.0, 10.0, cost = 2.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1e-8), Relation.GE, 5.0)
            addRealRow(intArrayOf(z), doubleArrayOf(1.0), Relation.GE, 1.0)
        }.build(Sense.MINIMIZE).authorityWorkingModel()

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { solver ->
            val stopped = assertNotNull(
                solver.withFloatAllowance(LpFloatAllowance(work = 0L, iterations = 1)) {
                    solver.solve()
                },
            )
            assertFalse(stopped.optimal)
            assertEquals(LpFloatTermination.PIVOTS, solver.lastTermination)
            assertTrue(stopped.objective <= 7.0 + 1e-6)
            assertTrue(solver.hasRetainedFactors)
        }
    }

    private fun cancels(dense: DoubleArray): Boolean =
        abs(abs(dense[0]) - 1.0) < 1e-6 && abs(dense[0] + dense[1]) < 1e-6

    private fun isolatesSlack(dense: DoubleArray): Boolean = abs(dense[0] + 1e5) < 1e2 && abs(dense[1] - 1.0) < 1e-6

    // Each hook edits a solved vector in place and returns whether it did; `onBtran` sees only unit right-hand sides,
    // and `onFtran` also receives the unit row of its right-hand side, or -1.
    private fun perturbedSimplex(
        model: LpModel,
        refactorUpdateLimit: Int = LpEngineTuning.DEFAULT.defaultRefactorUpdateLimit,
        onBtran: (dense: DoubleArray, updates: Int) -> Boolean,
        onFtran: (dense: DoubleArray, unit: Int, updates: Int) -> Boolean = { _, _, _ -> false },
    ): RevisedSimplex = RevisedSimplex(
        model,
        refactorUpdateLimit = refactorUpdateLimit,
        scalingOptions = LpScalingOptions(enabled = false),
        basisSolverFactory = { matrix ->
            val delegate = KotlinBasisSolver(matrix)
            object : BasisSolver by delegate {
                override fun btran(x: IndexedVector, expectedDensity: Double) {
                    val unitRhs = x.count == 1
                    delegate.btran(x, expectedDensity)
                    if (!unitRhs) return
                    val dense = x.toDoubleArray()
                    if (onBtran(dense, delegate.updateCount)) x.scatter(dense)
                }

                override fun ftran(x: IndexedVector, expectedDensity: Double) {
                    val unit = if (x.count == 1) x.toDoubleArray().indexOfFirst { it == 1.0 } else -1
                    delegate.ftran(x, expectedDensity)
                    val dense = x.toDoubleArray()
                    if (onFtran(dense, unit, delegate.updateCount)) x.scatter(dense)
                }
            }
        },
    )

    private fun infeasibleFreeParallelRowsModel(): LpModel = LpBuilder().apply {
        val x = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
        val y = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
        addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 1.0)
        addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 2.0)
    }.build(Sense.MINIMIZE)

    private fun infeasibleFreeParallelRowsWithInequalitySlackModel(): LpModel = LpBuilder().apply {
        val x = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
        val y = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
        val z = addRealVar(0.0, 10.0, cost = 0.0)
        addRealRow(intArrayOf(x, y), doubleArrayOf(1e-5, 1e-5), Relation.EQ, 2.0)
        addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 1.0)
        addRealRow(intArrayOf(z), doubleArrayOf(1.0), Relation.GE, 3.0)
    }.build(Sense.MINIMIZE)
}
