package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolveQuality
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class RevisedSimplexNumericsTest {
    @Test
    fun `infeasible true costs should retain a source checked ray`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 2L) { addVar(0L, 1L, cost = 1L) }
        val solver = RevisedSimplex(model, iterationLimit = 1)

        assertNull(solver.solve())
        assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)

        assertNotNull(
            integerFarkasRay(
                model,
                assertNotNull(solver.infeasibleRay),
                basis = solver.infeasibleBasis,
                basisRow = solver.infeasibleRow,
            ),
        )
        solver.close()
    }

    @Test
    fun `fixed columns should contribute to the source objective`() {
        val b = LpBuilder()
        b.addVar(1L, 1L, cost = 1L)
        val x = b.addVar(0L, 2L, cost = 1L)
        b.addRow(mapOf(x to 1L), Relation.GE, 1L)
        val model = b.build(Sense.MINIMIZE)
        val solver = RevisedSimplex(model)

        val result = assertNotNull(solver.solve())

        assertEquals(2.0, result.objective)
        assertEquals(2L, integerDualLowerBoundCeil(model, result.duals))
        solver.close()
    }

    @Test
    fun `a numerical callback exception should preserve true costs before reuse`() {
        val b = LpBuilder()
        val x = b.addVar(0L, 2L, cost = 1L)
        b.addRow(mapOf(x to 1L), Relation.GE, 1L)
        val model = b.build(Sense.MINIMIZE)
        var fail = true
        val solver = RevisedSimplex(
            model,
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        if (fail) error("cleanup injected")
                        delegate.btran(x, expectedDensity)
                    }
                }
            },
        )

        assertFailsWith<IllegalStateException> { solver.solve() }
        fail = false
        val result = assertNotNull(solver.solve())

        assertEquals(1.0, result.objective)
        assertEquals(1L, integerDualLowerBoundCeil(model, result.duals))
        solver.close()
    }

    @Test
    fun `an underestimated Devex weight should be corrected before the solve continues`() {
        lateinit var factors: DistortingBasisSolver
        val simplex = RevisedSimplex(
            multiPivotFeasibilityModel(),
            basisSolverFactory = { matrix ->
                DistortingBasisSolver(KotlinBasisSolver(matrix)).also { factors = it }
            },
        )

        val result = assertNotNull(simplex.solve())

        assertTrue(factors.distorted, "the fixture must underestimate a selected Devex weight")
        assertTrue(simplex.lastDevexWeightCorrections > 0)
        assertTrue(result.primal.all { it >= -1e-7 })
        assertEquals(0L, integerDualLowerBoundCeil(multiPivotFeasibilityModel(), result.duals))
    }

    @Test
    fun `scaled Harris ministep should choose the stable finishing pivot`() {
        val b = LpBuilder()
        val narrow = b.addRealVar(0.0, 2_000_000.0, cost = 1e-6)
        val stable = b.addRealVar(0.0, 2.0, cost = 1.0005)
        b.addRealRow(intArrayOf(narrow, stable), doubleArrayOf(1e-6, 1.0), Relation.GE, 1.0)
        val model = b.build(Sense.MINIMIZE)
        val simplex = RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false))

        val result = assertNotNull(simplex.solve())

        assertEquals(stable, result.basis.basicVars.single())
        assertEquals(1, simplex.lastHarrisMinistepSelections)
        assertTrue(result.primal[stable] >= 1.0 - 1e-7)
        assertDualFeasible(model, result)
    }

    @Test
    fun `Harris should not enter a boxed column that cannot finish the long step`() {
        val b = LpBuilder()
        val flip = b.addRealVar(0.0, 1.0, cost = 0.0)
        val finishing = b.addRealVar(0.0, 20.0, cost = 1.0)
        val short = b.addRealVar(0.0, 0.1, cost = 10.00000001)
        b.addRealRow(intArrayOf(flip, finishing, short), doubleArrayOf(1.0, 1.0, 10.0), Relation.GE, 10.0)

        val model = b.build(Sense.MINIMIZE)
        val result = assertNotNull(RevisedSimplex(model).solve())

        assertEquals(finishing, result.basis.basicVars.single())
        assertEquals(VarStatus.AT_UPPER, result.basis.status[flip])
        assertEquals(VarStatus.AT_LOWER, result.basis.status[short])
        assertTrue(result.primal[flip] + result.primal[finishing] + 10.0 * result.primal[short] >= 10.0 - 1e-7)
        assertDualFeasible(model, result)
    }

    @Test
    fun `near tolerance infeasibility should rebuild once before producing a certificate`() {
        val model = nearToleranceInfeasibleModel()
        val simplex = RevisedSimplex(model, iterationLimit = 2)

        assertNull(simplex.solve())

        assertEquals(1, simplex.lastMetrics.numericalRecoveryRefactorizations)
        assertEquals(2, simplex.lastRefactorizations)
        val ray = assertNotNull(simplex.infeasibleRay)
        assertNotNull(
            integerFarkasRay(model, ray, basis = simplex.infeasibleBasis, basisRow = simplex.infeasibleRow),
            "the retried float candidate must still certify against authoritative source data",
        )
    }

    @Test
    fun `a bound flip found on carried values should certify after a refresh`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 20L)
        val flip = builder.addVar(0L, 1L, cost = 1L)
        val finishing = builder.addVar(0L, 20L, cost = 2L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(x, flip, finishing), longArrayOf(-10L, 1L, 1L), Relation.GE, 0L)
        repeat(62) { builder.addRow(intArrayOf(finishing), longArrayOf(1L), Relation.LE, 20L + it) }
        val authority = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
        val model = assertNotNull(LpExactState(authority).toWorkingModel())
        RevisedSimplex(model).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(solver.lastMetrics.dualLeavingIndexedSelections > 0L)
            assertEquals(VarStatus.AT_UPPER, result.basis.status[flip])
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certifyLpResult(model, solver, result).verdict)
        }
    }

    @Test
    fun `a failed near tolerance rebuild should decline without an infeasibility claim`() {
        lateinit var factors: FailingRefactorBasisSolver
        val simplex = RevisedSimplex(
            nearToleranceInfeasibleModel(),
            basisSolverFactory = { matrix ->
                FailingRefactorBasisSolver(KotlinBasisSolver(matrix), failAt = 2).also { factors = it }
            },
        )

        assertNull(simplex.solve())

        assertEquals(3, factors.refactorizations)
        assertEquals(1, simplex.lastMetrics.numericalRecoveryRefactorizations)
        assertEquals(1, simplex.lastSingularRefactorizations)
        assertNull(simplex.infeasibleBasis)
        assertNull(simplex.infeasibleRay)
        simplex.close()
        assertTrue(factors.closed)
    }

    @Test
    fun `basis failure after a pivot should discard the partial solve`() {
        var fail = true
        val model = multiPivotFeasibilityModel()
        val simplex = RevisedSimplex(model, basisSolverFactory = { matrix ->
            val delegate = KotlinBasisSolver(matrix)
            object : BasisSolver by delegate {
                override fun btran(x: IndexedVector, expectedDensity: Double) {
                    if (fail && delegate.updateCount > 0) throw BasisArithmeticException("injected after pivot")
                    delegate.btran(x, expectedDensity)
                }
            }
        })

        assertNull(simplex.solve())

        assertTrue(simplex.lastPivots > 0)
        assertNull(simplex.infeasibleBasis)
        assertNull(simplex.infeasibleRay)
        fail = false
        val recovered = assertNotNull(simplex.resolveBounds())
        assertTrue(recovered.optimal)
        assertEquals(1, recovered.refactorizations)
        simplex.close()
    }

    @Test
    fun `a failed retained solve should retire its factors and optimal cut state`() {
        val builder = LpBuilder()
        repeat(3) { builder.addVar(0, 2) }
        builder.addRow(mapOf(0 to 1L, 1 to 1L), Relation.EQ, 1)
        builder.addRow(mapOf(1 to 1L, 2 to 1L), Relation.EQ, 1)
        builder.addRow(mapOf(0 to 1L, 2 to 1L), Relation.EQ, 1)
        val model = builder.build(Sense.MINIMIZE)
        for (gated in listOf(false, true)) {
            var fail = false
            var closed = 0
            val simplex = RevisedSimplex(model, basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        if (fail) throw BasisArithmeticException("injected retained solve")
                        delegate.ftran(x, expectedDensity)
                    }

                    override fun close() {
                        closed++
                        delegate.close()
                    }
                }
            })
            assertNotNull(simplex.solve())
            assertTrue(simplex.tableauCuts(TableauCutRequest(4, 0)).gomory.isNotEmpty())
            fail = true

            val result = if (gated) simplex.resolveGated(BooleanArray(3) { true }) else simplex.resolveBounds()

            assertNull(result)
            assertEquals(1, closed)
            assertTrue(simplex.tableauCuts(TableauCutRequest(4, 0)).gomory.isEmpty())
            assertNull(simplex.infeasibleRay)
            simplex.close()
        }
    }

    @Test
    fun `unrelated factory errors should not be classified as numerical declines`() {
        for (failure in listOf(ArithmeticException("unrelated"), IllegalArgumentException("invalid"))) {
            val simplex = RevisedSimplex(multiPivotFeasibilityModel(), basisSolverFactory = { throw failure })

            val thrown = assertFailsWith<RuntimeException> { simplex.solve() }

            assertSame(failure, thrown)
        }
    }

    @Test
    fun `refactorUpdateLimit above fifty should carry default basis updates without early backend rebuilds`() {
        val links = 56
        val builder = LpBuilder()
        val vars = IntArray(links + 1) { index ->
            builder.addVar(if (index == 0) 1L else 0L, 10L, cost = 1L)
        }
        for (row in 0 until links) {
            builder.addRow(intArrayOf(vars[row], vars[row + 1]), longArrayOf(-1L, 1L), Relation.GE, 0L)
        }
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(
            model,
            refactorUpdateLimit = 64,
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(result.optimal)
            assertTrue(result.pivots >= 55, "expected at least 55 pivots, got ${result.pivots}")
            assertEquals(0, solver.lastMetrics.backendRequestedRefactorizations)
            assertEquals(0, solver.lastMetrics.updateLimitRefactorizations)
            assertEquals((links + 1).toDouble(), result.objective, 1e-9)
        }
    }

    @Test
    fun `bad solve quality on a fresh basis should not trigger numerical recovery`() {
        val builder = LpBuilder()
        repeat(10) {
            val x = builder.addVar(0L, 10L, cost = 1L)
            builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        }
        val model = builder.build(Sense.MINIMIZE)
        var distortions = 0
        var freshQualityChecks = 0

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        delegate.btran(x, expectedDensity)
                        if (delegate.updateCount == 0 && distortions < 8) {
                            val scaled = x.toDoubleArray()
                            for (i in scaled.indices) scaled[i] *= 10.0
                            x.scatter(scaled)
                            distortions++
                        }
                    }

                    override fun solveQuality(
                        rhs: DoubleArray,
                        solution: IndexedVector,
                        transpose: Boolean,
                    ): BasisSolveQuality {
                        if (delegate.updateCount == 0) {
                            freshQualityChecks++
                            return BasisSolveQuality(1e-4, 1e-4)
                        }
                        return delegate.solveQuality(rhs, solution, transpose)
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(result.optimal)
            assertEquals(8, distortions)
            assertEquals(0, freshQualityChecks)
            assertEquals(0, solver.lastMetrics.numericalRecoveryRefactorizations)
            assertEquals(10.0, result.objective, 1e-9)
        }
    }

    private fun multiPivotFeasibilityModel(): LpModel {
        val b = LpBuilder()
        val x1 = b.addVar(0L, 10L)
        val x2 = b.addVar(0L, 10L)
        val x3 = b.addVar(0L, 10L)
        b.addRow(intArrayOf(x1, x2), longArrayOf(1L, 1L), Relation.GE, 3L)
        b.addRow(intArrayOf(x2, x3), longArrayOf(1L, 1L), Relation.GE, 4L)
        b.addRow(intArrayOf(x1, x3), longArrayOf(1L, 1L), Relation.GE, 5L)
        return b.build(Sense.MINIMIZE)
    }

    private fun nearToleranceInfeasibleModel(): LpModel {
        val b = LpBuilder()
        val x = b.addRealVar(0.0, 2.0)
        b.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
        b.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.LE, 0.9999995)
        return b.build(Sense.MINIMIZE)
    }

    private fun assertDualFeasible(model: LpModel, result: FloatLpResult) {
        for (j in 0 until model.numVars) {
            if (result.basis.status[j] == VarStatus.BASIC) continue
            var activity = 0.0
            if (j < model.n) {
                model.forEachInColumnD(j) { i, value -> activity += result.duals[i] * value }
            } else {
                activity = result.duals[j - model.n]
            }
            val reducedCost = model.costD(j) - activity
            when (result.basis.status[j]) {
                VarStatus.AT_LOWER -> assertTrue(reducedCost >= -1e-7, "column $j reduced cost $reducedCost")
                VarStatus.AT_UPPER -> assertTrue(reducedCost <= 1e-7, "column $j reduced cost $reducedCost")
                VarStatus.FREE -> assertTrue(kotlin.math.abs(reducedCost) <= 1e-7)
                VarStatus.FIXED -> Unit
                VarStatus.BASIC -> Unit
            }
        }
    }
}

private class DistortingBasisSolver(private val delegate: BasisSolver) : BasisSolver by delegate {
    var distorted = false
        private set

    override fun btran(x: IndexedVector, expectedDensity: Double) {
        delegate.btran(x, expectedDensity)
        if (!distorted && delegate.updateCount > 0) {
            val scaled = x.toDoubleArray()
            for (i in scaled.indices) scaled[i] *= 10.0
            x.scatter(scaled)
            distorted = true
        }
    }
}

private class FailingRefactorBasisSolver(private val delegate: BasisSolver, private val failAt: Int) :
    BasisSolver by delegate {
    var refactorizations = 0
        private set
    var closed = false
        private set

    override fun refactorize(basicIndex: IntArray): Boolean {
        refactorizations++
        return refactorizations < failAt && delegate.refactorize(basicIndex)
    }

    override fun refactorizeRepairing(basicIndex: IntArray, control: BasisRepairControl) = null

    override fun close() {
        closed = true
        delegate.close()
    }
}
