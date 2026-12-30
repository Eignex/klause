package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DualSimplexPhaseSmallPivotTest {

    @Test
    fun `unconfirmed cancellation noise on a free column should not block numerical dual infeasibility`() {
        val model = infeasibleFreeParallelRowsModel()
        var injectedOnFreshBasis = false

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        val unitRhs = x.count == 1
                        delegate.btran(x, expectedDensity)
                        if (unitRhs) {
                            val dense = x.toDoubleArray()
                            if (abs(abs(dense[0]) - 1.0) < 1e-6 && abs(dense[0] + dense[1]) < 1e-6) {
                                dense[1] += 1e-15
                                x.scatter(dense)
                                if (delegate.updateCount == 0) injectedOnFreshBasis = true
                            }
                        }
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
        for (delta in listOf(1e-8, 1e-14)) {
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
    fun `large independent ftran discrepancy on a near-cancelling column should decline infeasibility`() {
        val model = infeasibleFreeParallelRowsModel()
        var injectedFreshBtran = false
        var injectedFtran = false

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        val unitRhs = x.count == 1
                        delegate.btran(x, expectedDensity)
                        if (unitRhs) {
                            val dense = x.toDoubleArray()
                            if (abs(abs(dense[0]) - 1.0) < 1e-6 && abs(dense[0] + dense[1]) < 1e-6) {
                                dense[1] += 1e-15
                                x.scatter(dense)
                                if (delegate.updateCount == 0) injectedFreshBtran = true
                            }
                        }
                    }

                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        delegate.ftran(x, expectedDensity)
                        if (injectedFreshBtran && delegate.updateCount == 0) {
                            val dense = x.toDoubleArray()
                            dense[0] = -1e-5
                            dense[1] = -1e-5
                            x.scatter(dense)
                            injectedFtran = true
                            injectedFreshBtran = false
                        }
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

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        val unitRhs = x.count == 1
                        delegate.btran(x, expectedDensity)
                        if (unitRhs && delegate.updateCount > 0) {
                            val dense = x.toDoubleArray()
                            if (abs(abs(dense[0]) - 1.0) < 1e-6 && abs(dense[0] + dense[1]) < 1e-6) {
                                dense[1] += 1e-9
                                x.scatter(dense)
                                drifted = true
                            }
                        }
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

    private fun infeasibleFreeParallelRowsModel(): LpModel = LpBuilder().apply {
        val x = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
        val y = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
        addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 1.0)
        addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 2.0)
    }.build(Sense.MINIMIZE)
}
