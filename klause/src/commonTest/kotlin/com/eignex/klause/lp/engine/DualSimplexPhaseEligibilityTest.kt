package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DualSimplexPhaseEligibilityTest {

    @Test
    fun `dense and indexed sparse eligibility scans should match on mixed bounds and both violation directions`() {
        val builder = LpBuilder()
        val fixed = builder.addVar(2L, 2L, cost = 4L)
        val vars = IntArray(24) { i ->
            val cost = if (i % 2 == 1) -((i % 5) + 1).toLong() else ((i % 7) + 1).toLong()
            builder.addVar(0L, 3L, cost = cost)
        }
        for (row in 0 until 10) {
            val cols = IntArray(6) { k -> if (k == 0) fixed else vars[(row * 2 + k) % vars.size] }
            val coeffs = LongArray(6) { k -> if (k % 2 == 0) 1L else 2L }
            val relation = if (row % 2 == 0) Relation.GE else Relation.LE
            val rhs = if (relation == Relation.GE) 9L else 14L
            builder.addRow(cols, coeffs, relation, rhs)
        }
        builder.addRow(intArrayOf(vars[0], vars[2]), longArrayOf(1L, 1L), Relation.GE, 4L)
        val model = builder.build(Sense.MINIMIZE).authorityWorkingModel()

        val dense = RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 0.01),
        ).use { assertNotNull(it.solve()) }
        val sparse = RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 100.0),
        ).use { assertNotNull(it.solve()) }

        val denseChecked = verifyExactBasis(model, dense.basis)
        val sparseChecked = verifyExactBasis(model, sparse.basis)
        assertTrue(dense.optimal && sparse.optimal)
        assertTrue(denseChecked.complementary && sparseChecked.complementary)
        assertEquals(assertNotNull(denseChecked.bound).value, assertNotNull(sparseChecked.bound).value)
        assertEquals(dense.pivots, sparse.pivots)
        assertContentEquals(dense.basis.basicVars, sparse.basis.basicVars)
    }

    @Test
    fun `dense eligibility scan should keep flipped nonbasic sign states synchronized across pivots`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 10L, cost = 1L)
        val flipA = builder.addVar(0L, 1L, cost = 1L)
        val flipB = builder.addVar(0L, 1L, cost = 2L)
        val finish = builder.addVar(0L, 20L, cost = 5L)
        val reserve = builder.addVar(0L, 20L, cost = 9L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(x, flipA, flipB, finish), longArrayOf(-10L, 1L, 1L, 1L), Relation.GE, 0L)
        builder.addRow(intArrayOf(flipA, flipB, reserve), longArrayOf(2L, 2L, -1L), Relation.LE, 1L)
        val model = builder.build(Sense.MINIMIZE).authorityWorkingModel()

        val result = RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 0.01),
        ).use { assertNotNull(it.solve()) }
        val checked = verifyExactBasis(model, result.basis)

        assertTrue(result.optimal)
        assertTrue(checked.complementary)
        assertEquals(assertNotNull(checked.bound).value.toDouble(), result.objective, 1e-9)
        assertEquals(0.5, result.primal[flipA] + result.primal[flipB], 1e-9)
    }

    @Test
    fun `dense eligibility scan should compact small pivots without dropping later candidates`() {
        val builder = LpBuilder()
        val early = builder.addRealVar(0.0, 10.0, cost = 4.0)
        val tiny = builder.addRealVar(0.0, 1.0, cost = 100.0)
        val cheaper = builder.addRealVar(0.0, 10.0, cost = 1.0)
        builder.addRealRow(intArrayOf(early, tiny, cheaper), doubleArrayOf(1.0, 1e-8, 1.0), Relation.GE, 3.0)
        builder.addRealRow(intArrayOf(early, cheaper), doubleArrayOf(1.0, 1.0), Relation.LE, 10.0)
        val model = builder.build(Sense.MINIMIZE)

        val result = RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 0.01),
        ).use { assertNotNull(it.solve()) }

        assertTrue(result.optimal)
        assertEquals(3.0, result.objective, 1e-9)
        assertEquals(3.0, result.primal[cheaper], 1e-9)
        assertEquals(0.0, result.primal[early], 1e-9)
    }

    @Test
    fun `dense eligibility scan should support free columns alongside bounded columns`() {
        val builder = LpBuilder()
        val freeVar = builder.addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
        val pos = builder.addRealVar(0.0, 20.0, cost = 2.0)
        val alt = builder.addRealVar(0.0, 20.0, cost = 5.0)
        builder.addRealRow(intArrayOf(freeVar, pos), doubleArrayOf(1.0, 1.0), Relation.EQ, 4.0)
        builder.addRealRow(intArrayOf(freeVar, alt), doubleArrayOf(-1.0, 1.0), Relation.GE, 1.0)
        val model = builder.build(Sense.MINIMIZE)

        val result = RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 0.01),
        ).use { assertNotNull(it.solve()) }

        assertTrue(result.optimal)
        assertEquals(10.0, result.objective, 1e-9)
        assertEquals(4.0, result.primal[freeVar] + result.primal[pos], 1e-9)
        assertTrue(result.primal[alt] - result.primal[freeVar] >= 1.0 - 1e-7)
    }

    @Test
    fun `dense gated dual solve should keep unenforced row slacks blocked`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 10L, cost = 1L)
        val y = builder.addVar(0L, 10L, cost = 2L)
        builder.addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.GE, 3L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 5L)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 0.01),
        ).use { solver ->
            val gated = assertNotNull(solver.resolveGated(booleanArrayOf(true, false)))
            assertTrue(gated.optimal)
            assertEquals(3.0, gated.objective, 1e-9)
            assertEquals(3.0, gated.primal[x], 1e-9)

            val full = assertNotNull(solver.resolveGated(booleanArrayOf(true, true)))
            assertTrue(full.optimal)
            assertEquals(5.0, full.objective, 1e-9)
            assertEquals(5.0, full.primal[x], 1e-9)
        }
    }

    @Test
    fun `non-finite pivotal row entry should fall back and reject the numerical iteration`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 10.0, cost = 1.0)
        val y = builder.addRealVar(0.0, 10.0, cost = 2.0)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.GE, 3.0)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 0.01),
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        val unitRhs = x.count == 1
                        delegate.btran(x, expectedDensity)
                        if (unitRhs) x.scatter(doubleArrayOf(Double.POSITIVE_INFINITY))
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertEquals(LpFloatTermination.NUMERICAL, solver.lastTermination)
        }
    }

    @Test
    fun `negative zero pivot row underflow should be ignored as zero in indexed eligibility scan`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 10.0, cost = 1.0)
        val y = builder.addRealVar(0.0, Double.POSITIVE_INFINITY, cost = 1.0)
        val z = builder.addRealVar(0.0, 0.0, cost = 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.LE, -1.0)
        builder.addRealRow(intArrayOf(z, y), doubleArrayOf(1.0, 1e-320), Relation.LE, 1.0)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 0.01),
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        val unitRhs = x.count == 1
                        delegate.btran(x, expectedDensity)
                        if (unitRhs && x[0] != 0.0) {
                            val dense = x.toDoubleArray()
                            dense[1] = -1e-10
                            x.scatter(dense)
                        }
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertNotNull(solver.infeasibleRay)
        }
    }
}
