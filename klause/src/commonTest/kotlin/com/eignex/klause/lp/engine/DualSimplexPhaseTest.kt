package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.linalg.SparseMatrix
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DualSimplexPhaseTest {

    @Test
    fun `compact sparse dual solve should carry basic values and match exact optimum`() {
        val compact = compactChainModel(firstLower = 1L, lastUpper = 10L)
        val exact = compact.authorityWorkingModel()
        assertNull(compact.exactState)
        var ftranCalls = 0
        val compactResult = RevisedSimplex(
            compact,
            basisSolverFactory = hookedBasisSolvers(onFtran = { solve ->
                ftranCalls++
                solve()
            }),
        ).use { solver ->
            val result = assertNotNull(solver.solve())
            assertTrue(solver.lastMetrics.dualLeavingIndexedSelections > 0L)
            assertTrue(solver.lastMetrics.dualLeavingRowsInspected < 3L * compact.m)
            assertTrue(ftranCalls <= 2 * result.pivots + 2)
            result
        }
        val exactResult = RevisedSimplex(exact).use { assertNotNull(it.solve()) }

        assertTrue(compactResult.optimal)
        assertEquals(exactResult.objective, compactResult.objective, 1e-9)
        assertContentEquals(exactResult.basis.basicVars, compactResult.basis.basicVars)
        assertEquals(7L, integerDualLowerBoundCeil(compact, compactResult.duals))
    }

    @Test
    fun `compact infeasible sparse dual solve should carry values and retain a valid Farkas ray`() {
        val compact = compactChainModel(firstLower = 2L, lastUpper = 1L)
        val exact = compact.authorityWorkingModel()
        assertNull(compact.exactState)

        RevisedSimplex(compact).use { solver ->
            assertNull(solver.solve())

            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertTrue(solver.lastMetrics.dualLeavingIndexedSelections > 0L)
            val ray = assertNotNull(solver.infeasibleRay)
            assertNotNull(
                integerFarkasRay(compact, ray),
            )
            RevisedSimplex(exact).use { exactSolver ->
                assertNull(exactSolver.solve())
                assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, exactSolver.lastTermination)
                assertContentEquals(
                    assertNotNull(exactSolver.infeasibleBasis).basicVars,
                    assertNotNull(solver.infeasibleBasis).basicVars,
                )
            }
        }
    }

    @Test
    fun `compact dual solve with fixed columns and bound flips should stay sound`() {
        val builder = LpBuilder()
        val fixedCol = builder.addVar(2L, 2L, cost = 3L)
        val x = builder.addVar(0L, 20L)
        val flip = builder.addVar(0L, 1L, cost = 1L)
        val finishing = builder.addVar(0L, 20L, cost = 2L)
        builder.addRow(intArrayOf(fixedCol, x), longArrayOf(1L, 1L), Relation.EQ, 3L)
        builder.addRow(intArrayOf(x, flip, finishing), longArrayOf(-10L, 1L, 1L), Relation.GE, 0L)
        repeat(64) { builder.addRow(intArrayOf(finishing), longArrayOf(1L), Relation.LE, 20L + it) }
        val model = builder.build(Sense.MINIMIZE)
        assertNull(model.exactState)

        RevisedSimplex(model).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(result.optimal)
            assertTrue(solver.lastMetrics.dualLeavingIndexedSelections > 0L)
            assertEquals(VarStatus.AT_UPPER, result.basis.status[flip])
            assertEquals(2.0, result.primal[fixedCol], 1e-9)
            assertEquals(1.0, result.primal[x], 1e-9)
            assertEquals(1.0, result.primal[flip], 1e-9)
            assertEquals(9.0, result.primal[finishing], 1e-9)
            assertEquals(25.0, result.objective, 1e-9)
            assertEquals(25L, integerDualLowerBoundCeil(model, result.duals))
        }
    }

    @Test
    fun `compact dual work limit stop should publish a sound lower bound with carried values`() {
        val model = compactChainModel(firstLower = 1L, lastUpper = 10L)
        assertNull(model.exactState)
        val fullWork = RevisedSimplex(model).use { solver ->
            assertNotNull(solver.solve())
            solver.lastWorkOps
        }

        RevisedSimplex(model, workLimit = fullWork / 2L).use { solver ->
            val result = assertNotNull(solver.solve())

            assertFalse(result.optimal)
            assertEquals(LpFloatTermination.WORK, solver.lastTermination)
            assertTrue(solver.lastMetrics.dualLeavingIndexedSelections > 0L)
            val bound = assertNotNull(integerDualLowerBoundCeil(model, result.duals))
            assertTrue(bound <= 7L, "stopped dual bound $bound must not exceed optimum 7")
            assertTrue(result.objective <= 7.0 + 1e-9)
        }
    }

    @Test
    fun `compact gated dual solve should carry values while skipping unenforced rows`() {
        val model = compactChainModel(firstLower = 1L, lastUpper = 10L)
        assertNull(model.exactState)
        val enforced = BooleanArray(model.m) { it != 5 }

        RevisedSimplex(model).use { solver ->
            val partial = assertNotNull(solver.resolveGated(enforced))
            assertTrue(partial.optimal)
            assertTrue(solver.lastMetrics.dualLeavingIndexedSelections > 0L)
            assertEquals(0.0, partial.primal[6], 1e-9)

            val full = assertNotNull(solver.resolveGated(BooleanArray(model.m) { true }))
            assertTrue(full.optimal)
            assertTrue(abs(full.primal[6] - 1.0) <= 1e-7)
        }
    }

    @Test
    fun `steepest edge weights should match exact inverse row norms across refactorizations`() {
        val builder = LpBuilder()
        val vars = IntArray(8) { builder.addVar(0L, 20L, cost = (it + 1).toLong()) }
        for (row in 0 until 7) {
            builder.addRow(intArrayOf(vars[row], vars[row + 1]), longArrayOf(2L, 3L), Relation.GE, 5L + row)
        }
        builder.addRow(intArrayOf(vars[0], vars[3], vars[7]), longArrayOf(1L, 2L, 1L), Relation.GE, 10L)
        val model = builder.build(Sense.MINIMIZE)
        var capturedMatrix: SparseMatrix? = null

        RevisedSimplex(
            model,
            refactorUpdateLimit = 2,
            basisSolverFactory = { matrix ->
                capturedMatrix = matrix
                KotlinBasisSolver(matrix)
            },
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { solver ->
            val result = assertNotNull(solver.solve())
            val checked = verifyExactBasis(model, result.basis)
            val weights = assertNotNull(result.basis.dualWeights)
            val expected = exactInverseRowWeights(assertNotNull(capturedMatrix), result.basis.basicVars)

            assertTrue(result.optimal)
            assertTrue(checked.complementary)
            assertEquals(assertNotNull(checked.bound).value.toDouble(), result.objective, 1e-9)
            for (row in expected.indices) assertEquals(expected[row], weights[row], 1e-9)
        }
    }

    @Test
    fun `extended basis should compute exact appended row weights on warm start`() {
        val baseModel = coupledRowsModel()
        val baseExact = assertNotNull(baseModel.authoritativeModel())
        val baseResult = solveUnscaled(baseModel)
        val baseWeights = assertNotNull(baseResult.basis.dualWeights)

        val extendedModel = coupledRowsModel {
            addRow(intArrayOf(0, 1), longArrayOf(1L, 1L), Relation.GE, 1L)
        }
        val extendedExact = assertNotNull(extendedModel.authoritativeModel())
        val extendedBasis = assertNotNull(baseResult.basis.extended(baseExact, extendedExact))
        val carriedWeights = assertNotNull(extendedBasis.dualWeights)
        var capturedMatrix: SparseMatrix? = null

        assertEquals(2, carriedWeights.size)
        assertEquals(baseWeights[0], carriedWeights[0], 1e-12)
        assertEquals(baseWeights[1], carriedWeights[1], 1e-12)
        val extendedResult = RevisedSimplex(
            extendedModel,
            basisSolverFactory = { matrix ->
                capturedMatrix = matrix
                KotlinBasisSolver(matrix)
            },
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { assertNotNull(it.solve(extendedBasis)) }
        val finalWeights = assertNotNull(extendedResult.basis.dualWeights)
        val expected = exactInverseRowWeights(assertNotNull(capturedMatrix), extendedResult.basis.basicVars)

        assertTrue(extendedResult.optimal)
        assertTrue(expected[2] > 1.0 + 1e-6)
        for (row in expected.indices) assertEquals(expected[row], finalWeights[row], 1e-9)
    }

    @Test
    fun `primal warm start should discard carried dual steepest edge weights`() {
        val initialModel = coupledRowsModel()
        val dualResult = solveUnscaled(initialModel)
        assertNotNull(dualResult.basis.dualWeights)

        val retargetedModel = coupledRowsModel(xCost = 10L, yCost = 1L)
        val primalResult = RevisedSimplex(
            retargetedModel,
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { assertNotNull(it.solvePrimal(dualResult.basis)) }
        val checked = verifyExactBasis(retargetedModel, primalResult.basis)

        assertTrue(primalResult.optimal)
        assertNull(primalResult.basis.dualWeights)
        assertTrue(checked.complementary)
        assertEquals(assertNotNull(checked.bound).value.toDouble(), primalResult.objective, 1e-9)
    }

    @Test
    fun `single step Harris entering selection should prefer smaller ratio when equal pivots tie`() {
        val builder = LpBuilder()
        val slightlyHigher = builder.addRealVar(0.0, 10.0, cost = 1.0 + 2e-8)
        val firstMinimum = builder.addRealVar(0.0, 10.0, cost = 1.0)
        val secondMinimum = builder.addRealVar(0.0, 10.0, cost = 1.0)
        builder.addRealRow(
            intArrayOf(slightlyHigher, firstMinimum, secondMinimum),
            doubleArrayOf(1.0, 1.0, 1.0),
            Relation.GE,
            1.0,
        )
        val model = builder.build(Sense.MINIMIZE)

        val result = solveUnscaled(model)

        assertTrue(result.optimal)
        assertEquals(firstMinimum, result.basis.basicVars.single())
        assertEquals(1.0, result.objective, 1e-12)
    }

    @Test
    fun `single step Harris entering selection should tighten bound across non finishing columns`() {
        val builder = LpBuilder()
        val lateWide = builder.addRealVar(0.0, 20.0, cost = 1.5e-7)
        val lead = builder.addRealVar(0.0, 20.0, cost = 0.0)
        val shortBox = builder.addRealVar(0.0, 0.1, cost = 1e-7)
        builder.addRealRow(
            intArrayOf(lateWide, lead, shortBox),
            doubleArrayOf(5.0, 1.0, 10.0),
            Relation.GE,
            10.0,
        )
        val model = builder.build(Sense.MINIMIZE)

        val result = solveUnscaled(model)

        assertTrue(result.optimal)
        assertEquals(lead, result.basis.basicVars.single())
        assertEquals(10.0, result.primal[lead], 1e-9)
        assertEquals(0.0, result.objective, 1e-12)
    }

    @Test
    fun `single step Harris entering selection should pick larger pivot from unordered candidates`() {
        val builder = LpBuilder()
        val stable = builder.addRealVar(0.0, 2.0, cost = 1.0005)
        val narrow = builder.addRealVar(0.0, 2_000_000.0, cost = 1e-6)
        builder.addRealRow(intArrayOf(stable, narrow), doubleArrayOf(1.0, 1e-6), Relation.GE, 1.0)
        val model = builder.build(Sense.MINIMIZE)

        val result = solveUnscaled(model)

        assertTrue(result.optimal)
        assertEquals(stable, result.basis.basicVars.single())
        assertEquals(1.0, result.primal[stable], 1e-9)
    }

    @Test
    fun `bound flips should produce an exact optimum across compact and exact dual solves`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 10L, cost = 1L)
        val flip1 = builder.addVar(0L, 1L, cost = 1L)
        val flip2 = builder.addVar(0L, 1L, cost = 2L)
        val finishing = builder.addVar(0L, 20L, cost = 5L)
        val backup = builder.addVar(0L, 20L, cost = 10L)
        val pad = builder.addVar(0L, 10L, cost = 1L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(x, flip1, flip2, finishing), longArrayOf(-10L, 1L, 1L, 1L), Relation.GE, 0L)
        builder.addRow(intArrayOf(flip1, backup), longArrayOf(2L, -1L), Relation.LE, 1L)
        repeat(64) { builder.addRow(intArrayOf(pad), longArrayOf(1L), Relation.LE, 20L + it) }
        val compact = builder.build(Sense.MINIMIZE)
        val exact = compact.authorityWorkingModel()

        for (model in listOf(compact, exact)) {
            RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
                val result = assertNotNull(solver.solve())
                val checked = verifyExactBasis(model, result.basis)

                assertTrue(result.optimal)
                assertTrue(checked.complementary)
                assertEquals(46.0, result.objective, 1e-9)
                assertEquals(assertNotNull(checked.bound).value.toDouble(), result.objective, 1e-9)
                assertEquals(VarStatus.BASIC, result.basis.status[flip1])
                assertEquals(VarStatus.AT_UPPER, result.basis.status[flip2])
                assertEquals(0.5, result.primal[flip1], 1e-9)
                assertEquals(1.0, result.primal[flip2], 1e-9)
                assertEquals(8.5, result.primal[finishing], 1e-9)
                assertEquals(0.0, result.primal[backup], 1e-9)
            }
        }
    }

    @Test
    fun `devex weight corrections should stay bounded per pivot across refactorizations`() {
        val builder = LpBuilder()
        val vars = IntArray(12) { builder.addVar(0L, 20L, cost = (it + 1).toLong()) }
        for (row in 0 until 10) {
            builder.addRow(
                intArrayOf(vars[row], vars[row + 1], vars[row + 2]),
                longArrayOf(2L, 3L, 1L),
                Relation.GE,
                6L,
            )
        }
        val model = builder.build(Sense.MINIMIZE)
        val tuning = LpEngineTuning.DEFAULT.copy(devexMaxCorrectionRetries = 2)
        var distortions = 0

        RevisedSimplex(
            model,
            refactorUpdateLimit = 2,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = tuning,
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        val unitRhs = x.count == 1
                        delegate.btran(x, expectedDensity)
                        if (unitRhs && delegate.updateCount > 0 && distortions < 16) {
                            val scaled = x.toDoubleArray()
                            for (i in scaled.indices) scaled[i] *= 8.0
                            x.scatter(scaled)
                            distortions++
                        }
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())
            val checked = verifyExactBasis(model, result.basis)

            assertTrue(result.optimal)
            assertTrue(checked.complementary)
            assertTrue(distortions > 0)
            assertTrue(solver.lastDevexWeightCorrections <= tuning.devexMaxCorrectionRetries * (result.pivots + 2))
        }
    }

    @Test
    fun `prepared crash start should solve multi-column objectives accurately`() {
        val builder = LpBuilder()
        val c1 = builder.addVar(0L, 10L, cost = 3L)
        val c2 = builder.addVar(0L, 10L, cost = 5L)
        val freeHelpers = IntArray(8) { builder.addVar(0L, 20L, cost = 0L) }
        for (i in freeHelpers.indices) {
            builder.addRow(
                intArrayOf(freeHelpers[i], c1, c2),
                longArrayOf(1L, 1L, if (i % 2 == 0) 1L else 0L),
                Relation.GE,
                4L,
            )
        }
        val model = builder.build(Sense.MINIMIZE).authorityWorkingModel()

        RevisedSimplex(
            model,
            pricing = LpPricingOptions(crashViolatedLogicals = true, numericalMode = true),
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { solver ->
            assertNotNull(solver.prepareLogicals())
            val result = assertNotNull(solver.resolveBounds())
            val checked = verifyExactBasis(model, result.basis)

            assertTrue(result.optimal)
            assertTrue(checked.complementary)
            assertEquals(0.0, result.objective, 1e-9)
        }
    }

    @Test
    fun `inaccurate pivotal row on updated factors should rebuild before declaring infeasibility`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 10L, cost = 0L)
        val y = builder.addVar(0L, 10L, cost = 0L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 2L)
        builder.addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.GE, 7L)
        val model = builder.build(Sense.MINIMIZE)
        var corrupted = false

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun btran(x: IndexedVector, expectedDensity: Double) {
                        delegate.btran(x, expectedDensity)
                        if (!corrupted && delegate.updateCount > 0) {
                            // Zeroing the pivotal row eliminates every entering column despite a large violation.
                            x.clear()
                            corrupted = true
                        }
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(corrupted)
            assertTrue(result.optimal)
            assertTrue(result.primal[x] >= 2.0 - 1e-7)
            assertTrue(result.primal[x] + result.primal[y] >= 7.0 - 1e-7)
        }
    }

    @Test
    fun `sparse and dense pivot row formation should agree on exact optimum`() {
        val builder = LpBuilder()
        val vars = IntArray(40) { i -> builder.addVar(0L, 1L, cost = ((i * 7) % 13 + 1).toLong()) }
        for (row in 0 until 12) {
            val cols = IntArray(10) { k -> vars[(row * 3 + k) % vars.size] }
            val coeffs = LongArray(10) { 1L }
            builder.addRow(cols, coeffs, Relation.GE, 2L)
        }
        val model = builder.build(Sense.MINIMIZE).authorityWorkingModel()

        val forcedSparse = RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 100.0),
        ).use { assertNotNull(it.solve()) }
        val forcedDense = RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(dualPivotRowDenseRatio = 0.01),
        ).use { assertNotNull(it.solve()) }
        val defaultResult = RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { assertNotNull(it.solve()) }

        val sparseChecked = verifyExactBasis(model, forcedSparse.basis)
        val denseChecked = verifyExactBasis(model, forcedDense.basis)
        val defaultChecked = verifyExactBasis(model, defaultResult.basis)
        assertTrue(forcedSparse.optimal && forcedDense.optimal && defaultResult.optimal)
        assertTrue(sparseChecked.complementary && denseChecked.complementary && defaultChecked.complementary)
        assertEquals(assertNotNull(sparseChecked.bound).value, assertNotNull(denseChecked.bound).value)
        assertEquals(assertNotNull(sparseChecked.bound).value, assertNotNull(defaultChecked.bound).value)
    }

    @Test
    fun `negligible btran residue should preserve exact optimum and complementarity`() {
        val builder = LpBuilder()
        val numCols = 48
        val vars = IntArray(numCols) { i -> builder.addVar(0L, 10L, cost = (i + 1).toLong()) }
        builder.addRow(intArrayOf(vars[0], vars[1]), longArrayOf(1L, 1L), Relation.GE, 3L)
        val allCols = IntArray(numCols) { vars[it] }
        val ones = LongArray(numCols) { 1L }
        repeat(20) { builder.addRow(allCols, ones, Relation.LE, 500L + it) }
        val model = builder.build(Sense.MINIMIZE)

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
                            for (row in 1 until dense.size) {
                                if (dense[row] == 0.0) dense[row] = 1e-16
                            }
                            x.scatter(dense)
                        }
                    }
                }
            },
        ).use { solver ->
            val result = assertNotNull(solver.solve())
            val checked = verifyExactBasis(model, result.basis)

            assertTrue(result.optimal)
            assertTrue(checked.complementary)
            assertEquals(3.0, result.objective, 1e-9)
            assertEquals(3.0, assertNotNull(checked.bound).value.toDouble(), 1e-9)
        }
    }

    @Test
    fun `partitioned bound flipping ratio test should handle many unsorted and tied ratios`() {
        val builder = LpBuilder()
        val numBounded = 40
        // Deliberately unsorted costs with repeated ties (including zero-cost degenerate columns).
        val costs = LongArray(numBounded) { i ->
            when {
                i % 10 == 0 -> 0L
                else -> ((i * 11) % 7 + 1).toLong()
            }
        }
        val bounded = IntArray(numBounded) { i -> builder.addVar(0L, 1L, cost = costs[i]) }
        val unbounded = builder.addVar(0L, 100L, cost = 10L)
        val allCols = IntArray(numBounded + 1) { if (it < numBounded) bounded[it] else unbounded }
        val ones = LongArray(numBounded + 1) { 1L }
        builder.addRow(allCols, ones, Relation.GE, 25L)
        val model = builder.build(Sense.MINIMIZE).authorityWorkingModel()

        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = assertNotNull(solver.solve())
            val checked = verifyExactBasis(model, result.basis)

            assertTrue(result.optimal)
            assertTrue(checked.complementary)
            val expectedMin = costs.sorted().take(25).sum().toDouble()
            assertEquals(expectedMin, result.objective, 1e-9)
            assertEquals(expectedMin, assertNotNull(checked.bound).value.toDouble(), 1e-9)
        }
    }

    @Test
    fun `cached fixed column presence should track bound adoptions and pops`() {
        val base = LpBuilder().apply {
            val cheap = addVar(0L, 10L, cost = 1L)
            val alt = addVar(0L, 10L, cost = 5L)
            addRow(intArrayOf(cheap, alt), longArrayOf(1L, 1L), Relation.GE, 4L)
        }.build(Sense.MINIMIZE)
        val trail = LpBoundTrail(assertNotNull(base.authoritativeModel()))

        RevisedSimplex(assertNotNull(trail.state.toWorkingModel())).use { solver ->
            val initial = assertNotNull(solver.solve())
            assertEquals(4.0, initial.objective, 1e-9)

            trail.push()
            assertTrue(
                trail.assertBound(
                    column = 0,
                    upper = true,
                    side = ExactLpSide(ExactLpNumber.of(0L)),
                    witness = 1L,
                ),
            )
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
            val fixed = assertNotNull(solver.resolveBounds())
            val fixedChecked = verifyExactBasis(assertNotNull(trail.state.toWorkingModel()), fixed.basis)
            assertTrue(fixed.optimal && fixedChecked.complementary)
            assertEquals(0.0, fixed.primal[0], 1e-9)
            assertEquals(20.0, fixed.objective, 1e-9)

            assertTrue(trail.pop(0))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
            val restored = assertNotNull(solver.resolveBounds())
            val restoredChecked = verifyExactBasis(assertNotNull(trail.state.toWorkingModel()), restored.basis)
            assertTrue(restored.optimal && restoredChecked.complementary)
            assertEquals(4.0, restored.objective, 1e-9)
        }
    }

    @Test
    fun `optimal solve with primal residual drift on updated basis should refactor and recover`() {
        val model = coupledRowsModel()
        RevisedSimplex(
            model,
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun ftran(rhs: IndexedVector, density: Double) {
                        delegate.ftran(rhs, density)
                        if (delegate.updateCount > 0 && !rhs.retainForUpdate && rhs.count > 0) {
                            val drifted = rhs.toDoubleArray()
                            drifted[0] += 1e-5
                            rhs.scatter(drifted)
                        }
                    }
                }
            },
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { solver ->
            val result = assertNotNull(solver.solve())

            assertTrue(result.optimal)
            assertTrue(solver.scalingMetrics.sourcePrimalResidual <= SIMPLEX_FEASIBILITY_TOLERANCE)
            assertEquals(1.0, result.primal[0], 1e-9)
            assertEquals(1.0, result.primal[1], 1e-9)
            assertEquals(3.0, result.objective, 1e-9)
        }
    }

    @Test
    fun `numerical dual solve should decline infeasibility when a small pivot can restore feasibility`() {
        val model = smallPivotModel(yCost = 1.0, yUpper = 0.25)

        val result = solveAndCertify(
            model,
            context = LpSolveContext.finite(numerical = true),
            floatAccept = { true },
            acceptFloatInfeasibility = true,
        )

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        assertNull(result.floatInfeasibility)
    }

    @Test
    fun `numerical dual solve should decline optimality when a small pivot blocks the dual step`() {
        val scale = (1L shl 26).toDouble()
        val model = smallPivotModel(yCost = 8.0 * scale, yUpper = 2.0)

        val numerical = solveAndCertify(
            model,
            context = LpSolveContext.finite(numerical = true),
            floatAccept = { true },
            acceptFloatInfeasibility = true,
        )

        assertEquals(LpVerdict.INDETERMINATE, numerical.verdict)
        assertNull(numerical.floatOptimum)
    }

    @Test
    fun `cancellation noise on a free column should not block numerical dual infeasibility`() {
        val model = infeasibleFreeParallelRowsModel()
        var injected = false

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
                                injected = true
                            }
                        }
                    }
                }
            },
        ).use { solver ->
            assertNull(solver.solve())
            assertTrue(injected)
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertNotNull(solver.infeasibleRay)
        }
    }

    @Test
    fun `genuine multi-term small pivot on a free column should still decline numerical dual infeasibility`() {
        val model = LpBuilder().apply {
            val x = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
            val y = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 1.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0 + 1e-8, 1.0), Relation.EQ, 2.0)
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

    private fun smallPivotModel(yCost: Double, yUpper: Double): LpModel {
        val scale = (1L shl 26).toDouble()
        return LpBuilder().apply {
            val x = addRealVar(0.0, 2.0 * scale, cost = 1.0)
            val y = addRealVar(0.0, yUpper, cost = yCost)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0 / scale, 1.0), Relation.GE, 1.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.LE, 2.0 * scale)
        }.build(Sense.MINIMIZE)
    }

    private fun exactInverseRowWeights(matrix: SparseMatrix, basicVars: IntArray): DoubleArray {
        val m = basicVars.size
        val probe = IndexedVector(m)
        return KotlinBasisSolver(matrix).use { basisSolver ->
            assertTrue(basisSolver.refactorize(basicVars))
            DoubleArray(m) { row ->
                probe.unit(row)
                basisSolver.btran(probe, 1.0)
                val norm = probe.nrm2()
                norm * norm
            }
        }
    }

    private fun compactChainModel(firstLower: Long, lastUpper: Long, paddingRows: Int = 62): LpModel =
        LpBuilder().apply {
            addVar(firstLower, 10L, cost = 1L)
            repeat(5) { addVar(0L, 10L, cost = 1L) }
            addVar(0L, lastUpper, cost = 1L)
            repeat(6) { row ->
                addRow(intArrayOf(row, row + 1), longArrayOf(-1L, 1L), Relation.GE, 0L)
            }
            repeat(paddingRows) { addRow(intArrayOf(0), longArrayOf(1L), Relation.LE, 10L + it) }
        }.build(Sense.MINIMIZE)

    private fun solveUnscaled(model: LpModel): FloatLpResult =
        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { assertNotNull(it.solve()) }
}

private fun coupledRowsModel(xCost: Long = 1L, yCost: Long = 2L, extend: LpBuilder.() -> Unit = {}): LpModel =
    LpBuilder().apply {
        val x = addVar(0L, 10L, cost = xCost)
        val y = addVar(0L, 10L, cost = yCost)
        addRow(intArrayOf(x, y), longArrayOf(2L, 1L), Relation.GE, 3L)
        addRow(intArrayOf(x, y), longArrayOf(1L, 3L), Relation.GE, 4L)
        extend()
    }.build(Sense.MINIMIZE)
