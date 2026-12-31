package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisSolveQuality
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class RevisedSimplexScalingTest {

    @Test
    fun `scaled live factors should yield the tableau cuts of a fresh basis factorization`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 10L, cost = 1L)
        val y = builder.addVar(0L, 10L, cost = 1L)
        builder.addRow(intArrayOf(x, y), longArrayOf(1_000L, 2_000L), Relation.LE, 3_500L)
        builder.addRow(intArrayOf(x, y), longArrayOf(3L, -1L), Relation.LE, 2L)
        val model = builder.build(Sense.MAXIMIZE)
        val solver = RevisedSimplex(model)
        val result = assertNotNull(solver.solve())
        val request = TableauCutRequest(8, 8)
        val fresh = integerTableauCuts(model, result.basis, result.primal, request)

        val live = solver.tableauCuts(request)

        assertTrue(solver.scalingMetrics.applied)
        assertEquals(0, live.metrics.factorizations)
        assertTrue(live.gomory.isNotEmpty() && live.mir.isNotEmpty())
        assertEquals(fresh.gomory.map { it.key() }, live.gomory.map { it.key() })
        assertEquals(fresh.mir.map { it.key() }, live.mir.map { it.key() })
    }

    @Test
    fun `a scaled optimum should expose primal dual objective and residuals in source units`() {
        val model = mixedRealModel()
        val scaledSolver = RevisedSimplex(model)
        val unscaledSolver = RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false))

        val scaled = assertNotNull(scaledSolver.solve())
        val unscaled = assertNotNull(unscaledSolver.solve())

        assertTrue(scaledSolver.scalingMetrics.applied)
        assertEquals(unscaled.objective, scaled.objective, 1e-8)
        assertEquals(unscaled.primal[0], scaled.primal[0], 1e-8)
        assertEquals(unscaled.primal[1], scaled.primal[1], 1e-8)
        assertEquals(unscaled.duals[0], scaled.duals[0], 1e-12)
        assertTrue(scaled.primal[0] >= 5.0)
        assertTrue(scaled.primal[1] >= 0.0)
        assertTrue(1e-6 * scaled.primal[0] + 1e6 * scaled.primal[1] >= 2_000_000.0 - 1e-7)
        assertTrue(scaledSolver.scalingMetrics.sourcePrimalResidual <= 1e-7)
        assertTrue(scaledSolver.scalingMetrics.sourceBoundViolation <= 1e-7)
        assertTrue(scaledSolver.scalingMetrics.sourceBasicDualResidual <= 1e-12)
    }

    @Test
    fun `a scaled dual infeasibility ray should certify the source model`() {
        val model = infeasibleRealModel()
        val solver = RevisedSimplex(model)

        val result = solver.solve()

        assertNull(result)
        assertTrue(solver.scalingMetrics.applied)
        assertNotNull(solver.infeasibleRay)
        assertNotNull(
            integerFarkasRay(
                model,
                assertNotNull(solver.infeasibleRay),
            ),
        )
    }

    @Test
    fun `bound adoption should retain the scaled factors`() {
        val initial = mixedIntegerModel().authorityState()
        val solver = RevisedSimplex(assertNotNull(initial.toWorkingModel()))
        assertNotNull(solver.solve())
        assertTrue(solver.scalingMetrics.applied)
        val version = solver.scaleVersion
        val next = mixedIntegerModel(lower = 2L)

        assertTrue(
            solver.adopt(
                LpExactState(assertNotNull(next.authoritativeModel()), boundRevision = 1L),
                ExecutionControl.Never,
            ),
        )
        val reused = assertNotNull(solver.resolveBounds())
        val fresh = assertNotNull(RevisedSimplex(next).solve())

        assertTrue(reused.warmStarted)
        assertEquals(0, reused.refactorizations)
        assertEquals(fresh.objective, reused.objective, 1e-8)
        assertTrue(solver.scalingMetrics.applied)
        assertEquals(version, solver.scaleVersion)
    }

    @Test
    fun `an unsafe objective refresh should retire scaled factors and solve unscaled`() {
        val zero = ExactLpNumber.of(0L)
        val source = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn(0L, 1L), exactColumn(0L)),
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(1e-300))),
                listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(1e300))),
            ),
            rhs = longArrayOf(0L),
        )
        val trail = LpBoundTrail(source)
        val solver = RevisedSimplex(assertNotNull(trail.state.toWorkingModel()))
        assertNotNull(solver.solve())
        assertTrue(solver.scalingMetrics.applied)
        val scaledVersion = solver.scaleVersion
        val changed = ExactLpObjective(listOf(ExactLpNumber.ofIeee(1e300), zero, zero))
        assertTrue(trail.replaceObjective(changed))

        assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
        val result = assertNotNull(solver.resolveBounds())

        assertFalse(solver.scalingMetrics.applied)
        assertEquals(LpScalingDecline.UPDATE_UNSAFE, solver.scalingMetrics.decline)
        assertTrue(scaledVersion != solver.scaleVersion)
        assertEquals(0.0, result.objective, 0.0)
    }

    @Test
    fun `a projection losing bound refresh should fall back atomically`() {
        val trail = LpBoundTrail(exactScaledModel())
        val solver = RevisedSimplex(assertNotNull(trail.state.toWorkingModel()))
        assertNotNull(solver.solve())
        assertTrue(solver.scalingMetrics.applied)
        val tiny = ExactLpNumber.of(BigFraction.of(BIG_ONE, BIG_ONE shl 2000))

        assertTrue(trail.assertBound(0, false, ExactLpSide(tiny), 7L))
        assertTrue(solver.adopt(trail.state, ExecutionControl.Never))

        assertFalse(solver.scalingMetrics.applied)
        assertEquals(LpScalingDecline.UPDATE_UNSAFE, solver.scalingMetrics.decline)
        assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
        assertFalse(solver.scalingMetrics.applied)
    }

    @Test
    fun `fallback cleanup should retire the owner after failure`() {
        val trail = LpBoundTrail(exactScaledModel())
        val tracker = FallbackCleanupTracker()
        val solver = RevisedSimplex(
            assertNotNull(trail.state.toWorkingModel()),
            basisSolverFactory = { matrix -> FallbackCleanupSolver(KotlinBasisSolver(matrix), tracker) },
        )
        assertNotNull(solver.solve())
        val tiny = ExactLpNumber.of(BigFraction.of(BIG_ONE, BIG_ONE shl 2000))
        assertTrue(trail.assertBound(0, false, ExactLpSide(tiny), 7L))

        val failure = assertFailsWith<IllegalStateException> {
            solver.adopt(trail.state, ExecutionControl.Never)
        }

        assertSame(tracker.failure, failure)
        assertTrue(failure.suppressedExceptions.isEmpty())
        assertEquals(1, tracker.ownerCloses)
        assertFalse(solver.scalingMetrics.applied)
        solver.close()
        assertEquals(1, tracker.ownerCloses)
    }

    @Test
    fun `an unscaled retry should retain scaled attempt work and refactorizations`() {
        val model = mixedRealModel()
        var owners = 0
        val solver = RevisedSimplex(
            model,
            basisSolverFactory = { matrix ->
                owners++
                val scaled = owners == 1
                hookedBasisSolvers(onFtran = { solve ->
                    solve()
                    if (scaled) throw BasisArithmeticException("injected scaled failure")
                })(matrix)
            },
        )
        val unscaled = RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false))

        val result = assertNotNull(solver.solve())
        assertNotNull(unscaled.solve())

        assertEquals(2, owners)
        assertFalse(solver.scalingMetrics.applied)
        assertTrue(result.refactorizations >= 2)
        assertTrue(solver.lastWorkOps > unscaled.lastWorkOps)
    }

    @Test
    fun `equilibrated optimal residual check skips recovery on source rounding of large rows`() {
        val model = largeRowNonDyadicModel()
        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(numericalMode = true),
            numericalMode = true,
        ).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(result.optimal)
            assertTrue(solver.scalingMetrics.applied)
            assertTrue(solver.scalingMetrics.sourcePrimalResidual > 1e-7)
            assertEquals(0, solver.lastMetrics.numericalRecoveryRefactorizations)
            assertEquals(34.0 / 57.0, result.primal[0], 1e-7)
            assertEquals(23.0 / 57.0, result.primal[1], 1e-7)
        }
    }

    @Test
    fun `equilibrated optimal residual check recovers when scaled residual exceeds tolerance`() {
        val model = largeRowNonDyadicModel()
        var lastLeavingRow = -1
        var injected = false
        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(numericalMode = true),
            numericalMode = true,
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        if (x.count == 1) {
                            var unitRow = -1
                            x.forEachStored { row, _ -> unitRow = row }
                            lastLeavingRow = unitRow
                        }
                        delegate.btran(x, expectedDensity)
                    }

                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        delegate.ftran(x, expectedDensity)
                        if (delegate.updateCount == 1 && lastLeavingRow in 0..1) {
                            injected = true
                            val dense = x.toDoubleArray()
                            dense[1 - lastLeavingRow] += 1e-5
                            x.scatter(dense)
                        }
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(injected)
            assertTrue(result.optimal)
            assertTrue(solver.scalingMetrics.applied)
            assertTrue(solver.lastMetrics.numericalRecoveryRefactorizations > 0)
            assertEquals(34.0 / 57.0, result.primal[0], 1e-7)
            assertEquals(23.0 / 57.0, result.primal[1], 1e-7)
        }
    }

    @Test
    fun `exact mode optimal residual check recovers from unscaled primal drift on scaled rows`() {
        val scale = 1L shl 20
        val builder = LpBuilder()
        val x = builder.addVar(0L, 10L, cost = 1L)
        val y = builder.addVar(0L, 10L, cost = 2L)
        builder.addRow(intArrayOf(x, y), longArrayOf(scale, scale), Relation.GE, 3L * scale)
        builder.addRow(intArrayOf(x, y), longArrayOf(1L, 2L), Relation.GE, 4L)
        val model = builder.build(Sense.MINIMIZE)
        var injected = false
        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(numericalMode = false),
            numericalMode = false,
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun solveQuality(
                        rhs: DoubleArray,
                        solution: IndexedVector,
                        transpose: Boolean,
                    ): BasisSolveQuality = BasisSolveQuality(0.0, 0.0)

                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        delegate.ftran(x, expectedDensity)
                        if (delegate.updateCount > 0 && !x.retainForUpdate && x.count > 0) {
                            injected = true
                            val dense = x.toDoubleArray()
                            dense[0] += 1e-9
                            x.scatter(dense)
                        }
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(injected)
            assertTrue(result.optimal)
            assertTrue(solver.scalingMetrics.applied)
            assertTrue(solver.lastMetrics.numericalRecoveryRefactorizations > 0)
            assertEquals(2.0, result.primal[0], 1e-12)
            assertEquals(1.0, result.primal[1], 1e-12)
        }
    }

    @Test
    fun `numerical equilibrated optimal residual check does not amplify small row rounding`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 10.0, cost = 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1e-12), Relation.GE, 0.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.GE, 1.0)
        val model = builder.build(Sense.MINIMIZE)
        var injected = false
        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(numericalMode = true),
            numericalMode = true,
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun solveQuality(
                        rhs: DoubleArray,
                        solution: IndexedVector,
                        transpose: Boolean,
                    ): BasisSolveQuality = BasisSolveQuality(0.0, 0.0)

                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        delegate.ftran(x, expectedDensity)
                        if (delegate.updateCount > 0 && !x.retainForUpdate && x.count > 0) {
                            injected = true
                            val dense = x.toDoubleArray()
                            dense[0] += 1e-6
                            x.scatter(dense)
                        }
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(injected)
            assertTrue(result.optimal)
            assertTrue(solver.scalingMetrics.applied)
            assertTrue(solver.scalingMetrics.sourcePrimalResidual <= 1e-7)
            assertEquals(0, solver.lastMetrics.numericalRecoveryRefactorizations)
        }
    }

    private fun largeRowNonDyadicModel(): LpModel {
        val scale = 2.0.pow(50)
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 10.0, cost = 1.0)
        val y = builder.addRealVar(0.0, 10.0, cost = 1.5)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.GE, 1.0)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1.2 * scale, 2.34 * scale), Relation.GE, 1.66 * scale)
        return builder.build(Sense.MINIMIZE)
    }

    private fun mixedRealModel(): LpModel {
        val builder = LpBuilder()
        val x = builder.addRealVar(5.0, 15.0, cost = 3.0)
        val y = builder.addRealVar(0.0, 4.0, cost = 2.0)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1e-6, 1e6), Relation.GE, 2_000_000.0)
        return builder.build(Sense.MINIMIZE)
    }

    private fun infeasibleRealModel(): LpModel {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 1.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1e-6), Relation.GE, 2e-6)
        return builder.build(Sense.MINIMIZE)
    }

    private fun mixedIntegerModel(
        lower: Long = 0L,
    ): LpModel = singleRowLp(longArrayOf(1L, 1_000_000L), Relation.GE, 3_000_000L) {
        addVar(lower, 10L, cost = 1L)
        addVar(0L, 10L, cost = 2L)
    }

    private fun exactScaledModel() = exactModel(
        listOf(exactColumn(0L, 10L), exactColumn(0L, 10L), exactColumn(0L)),
        matrix = listOf(exactEntries(1L), exactEntries(1_000_000L)),
        rhs = longArrayOf(3_000_000L),
        costs = longArrayOf(1L, 2L, 0L),
    )
}

private class FallbackCleanupTracker {
    val failure = IllegalStateException("owner")
    var ownerCloses = 0
}

private class FallbackCleanupSolver(private val delegate: BasisSolver, private val tracker: FallbackCleanupTracker) :
    BasisSolver by delegate {
    override fun close() {
        tracker.ownerCloses++
        delegate.close()
        throw tracker.failure
    }
}
