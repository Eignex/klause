package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisSolveQuality
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.linalg.SparseMatrix
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RevisedSimplexRecoveryTest {
    @Test
    fun `late cancellation after unscaled fallback should withhold all publication`() {
        val b = LpBuilder()
        val x = b.addVar(0L, 2L, cost = 1L)
        b.addRow(mapOf(x to 1024L), Relation.GE, 1024L)
        val model = b.build(Sense.MINIMIZE).authorityWorkingModel()
        var fail = true
        var cancelled = false
        lateinit var solver: RevisedSimplex
        solver = RevisedSimplex(
            model,
            cancellation = ExecutionControl { cancelled },
            basisSolverFactory = hookedBasisSolvers(
                onFtran = { solve ->
                    if (fail) {
                        fail = false
                        throw BasisArithmeticException("initial solve")
                    }
                    solve()
                },
                onBtran = { solve ->
                    solve()
                    if (solver.lastPivots > 0) cancelled = true
                },
            ),
        )

        assertNull(solver.solve())

        assertEquals(LpFloatTermination.CANCELLED, solver.lastTermination)
        assertNull(solver.infeasibleRay)
        assertNull(solver.solvedExactState)
        assertTrue(solver.tableauCuts(TableauCutRequest(1, 0)).gomory.isEmpty())
        solver.close()
    }

    @Test
    fun `unscaled fallback should share the iteration allowance`() {
        val b = LpBuilder()
        val x = b.addVar(0L, 2L, cost = 1L)
        b.addRow(mapOf(x to 1024L), Relation.GE, 1024L)
        val model = b.build(Sense.MINIMIZE)
        var fail = true
        val solver = RevisedSimplex(
            model,
            iterationLimit = 2,
            basisSolverFactory = hookedBasisSolvers(onFtran = { solve ->
                if (fail) {
                    fail = false
                    throw BasisArithmeticException("first iteration")
                }
                solve()
            }),
        )

        val result = assertNotNull(solver.solve())

        assertFalse(result.optimal)
        assertFalse(solver.scalingMetrics.applied)
        assertEquals(LpFloatTermination.PIVOTS, solver.lastTermination)
        solver.close()
    }

    @Test
    fun `exact singularity should reject the numerical heading and permit a different source basis`() {
        val b = LpBuilder()
        repeat(2) { b.addVar(0L, 2L) }
        repeat(2) { b.addRow(mapOf(0 to 1L, 1 to 1L), Relation.EQ, 1L) }
        val model = b.build(Sense.MINIMIZE)
        val heading = intArrayOf(0, 1)
        val solver = RevisedSimplex(model, basisSolverFactory = { matrix ->
            val delegate = KotlinBasisSolver(matrix)
            object : BasisSolver by delegate {
                override fun refactorize(basicIndex: IntArray): Boolean =
                    delegate.refactorize(if (basicIndex.contentEquals(heading)) intArrayOf(2, 3) else basicIndex)
            }
        })
        val statuses = arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.FIXED, VarStatus.FIXED)
        val proposal = assertNotNull(solver.solve(Basis(heading, statuses)))
        assertEquals(ExactBasisDecline.SINGULAR, verifyExactBasis(model, proposal.basis).metrics.decline)
        assertTrue(solver.rejectSingularBasis(model, proposal.basis))

        val recovered = assertNotNull(solver.resolveBounds())

        assertFalse(recovered.basis.basicVars.contentEquals(heading))
        assertNotNull(verifyExactBasis(model, recovered.basis).witness)
        solver.close()
    }

    @Test
    fun `unrecoverable arithmetic failure should report numerical termination`() {
        val builder = LpBuilder()
        val column = builder.addVar(0L, 2L, cost = 1L)
        builder.addRow(mapOf(column to 1024L), Relation.GE, 1024L)
        RevisedSimplex(
            builder.build(Sense.MINIMIZE),
            basisSolverFactory = hookedBasisSolvers(onFtran = { throw BasisArithmeticException("numerical control") }),
        ).use { solver ->
            assertNull(solver.solve())

            assertEquals(LpFloatTermination.NUMERICAL, solver.lastTermination)
            assertNull(solver.infeasibleRay)
        }
    }

    @Test
    fun `scale fallback should not reaccept an exactly rejected heading`() {
        val state = LpExactState(
            exactModel(
                listOf(exactColumn(0L, 2L), exactColumn(0L)),
                matrix = listOf(exactEntries(-1024L)),
                rhs = longArrayOf(-1024L),
                costs = longArrayOf(1L, 0L),
            ),
        )
        val model = assertNotNull(state.toWorkingModel())
        var failScaled = false
        lateinit var solver: RevisedSimplex
        solver = RevisedSimplex(
            model,
            basisSolverFactory = hookedBasisSolvers(onFtran = { solve ->
                if (failScaled && solver.scalingMetrics.applied) throw BasisArithmeticException("scaled failure")
                solve()
            }),
        )
        val first = assertNotNull(solver.solve())
        assertTrue(solver.rejectSingularBasis(model, first.basis))
        failScaled = true

        assertNull(solver.solve())

        assertFalse(solver.scalingMetrics.applied)
        assertNull(solver.continuationBasis(model))
        assertNull(solver.solvedExactState)
        solver.close()
    }

    @Test
    fun `a repair resource stop should prevent further numerical retries`() {
        val b = LpBuilder()
        val x = b.addVar(0L, 2L)
        b.addRow(mapOf(x to 1L), Relation.GE, 1L)
        var builds = 0
        val solver = RevisedSimplex(
            b.build(Sense.MINIMIZE),
            workLimit = 100L,
            basisSolverFactory = hookedBasisSolvers(
                onRefactorize = {
                    builds++
                    false
                },
                onRepair = { control, _ ->
                    control.charge(100L)
                    control.check()
                    null
                },
            ),
        )

        assertNull(solver.solve())

        assertEquals(1, builds)
        assertTrue(solver.lastWorkOps >= 100L)
        assertNull(solver.infeasibleRay)
        solver.close()
    }

    @Test
    fun `an exactly rejected heading should not be reexported after a cold retry`() {
        val state = LpExactState(
            exactModel(
                listOf(exactColumn(0L, 2L), exactColumn(0L)),
                matrix = listOf(exactEntries(-1L)),
                rhs = longArrayOf(-1L),
                costs = longArrayOf(1L, 0L),
            ),
        )
        val model = assertNotNull(state.toWorkingModel())
        val solver = RevisedSimplex(model)
        val first = assertNotNull(solver.solve())
        assertTrue(solver.rejectSingularBasis(model, first.basis))

        assertNull(solver.solve())

        assertNull(solver.continuationBasis(model))
        assertNull(solver.solvedExactState)
        assertNull(solver.infeasibleRay)
        solver.close()
    }

    @Test
    fun `near threshold fresh residuals should solve under bounded restart allowance`() {
        val model = separateRows(40, 1L, Relation.LE, 0L) { addVar(0L, 1L, cost = -1L) }
        RevisedSimplex(
            model,
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun solveQuality(
                        rhs: DoubleArray,
                        solution: IndexedVector,
                        transpose: Boolean,
                    ): BasisSolveQuality = BasisSolveQuality(3e-8, 3e-8)
                }
            },
        ).use { solver ->
            val result = assertNotNull(
                solver.withFloatAllowance(LpFloatAllowance(work = 0L, iterations = 0, restarts = 2)) {
                    solver.solvePrimal()
                },
            )

            assertTrue(result.optimal)
            assertEquals(0.0, result.objective, 1e-9)
            assertTrue(verifyExactBasis(model, result.basis).complementary)
        }
    }

    @Test
    fun `warm started solver should inherit learned residual backoff across basis handoff`() {
        val parentModel = separateRows(40, 1L, Relation.LE, 0L) { addVar(0L, 1L, cost = -1L) }
        val childModel = separateRows(40, 1L, Relation.LE, 1L) { addVar(0L, 1L, cost = 1L) }
        val factory: (SparseMatrix) -> BasisSolver = { matrix ->
            val delegate = KotlinBasisSolver(matrix)
            object : BasisSolver by delegate {
                override fun solveQuality(
                    rhs: DoubleArray,
                    solution: IndexedVector,
                    transpose: Boolean,
                ): BasisSolveQuality = if (delegate.updateCount == 0) {
                    BasisSolveQuality(1e-12, 1e-12)
                } else {
                    BasisSolveQuality(3e-8, 3e-8)
                }
            }
        }
        val parentBasis = RevisedSimplex(parentModel, basisSolverFactory = factory).use { parent ->
            val first = assertNotNull(parent.solvePrimal())
            assertTrue(first.optimal)
            first.basis
        }

        RevisedSimplex(childModel, basisSolverFactory = factory).use { child ->
            val second = assertNotNull(
                child.withFloatAllowance(LpFloatAllowance(work = 0L, iterations = 0, restarts = 1)) {
                    child.solvePrimal(warm = parentBasis)
                },
            )

            assertTrue(second.optimal)
            assertEquals(0.0, second.objective, 1e-9)
            assertTrue(verifyExactBasis(childModel, second.basis).complementary)
        }
    }

    @Test
    fun `numerical failure on extreme matrix preserves equilibration instead of unscaled fallback`() {
        val model = LpBuilder().apply {
            val x = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
            val y = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
            val z = addRealVar(0.0, 1.0, cost = 1.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 1.0)
            addRealRow(intArrayOf(x, y), doubleArrayOf(1.0 + 1e-8, 1.0), Relation.EQ, 2.0)
            addRealRow(intArrayOf(z), doubleArrayOf(1e15), Relation.LE, 1e15)
        }.build(Sense.MINIMIZE).authorityWorkingModel()

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(numericalMode = true),
            numericalMode = true,
        ).use { solver ->
            assertNull(solver.solve())

            assertEquals(LpFloatTermination.NUMERICAL, solver.lastTermination)
            assertTrue(solver.scalingMetrics.applied)
            assertEquals(0, solver.scalingMetrics.fallbacks)
        }
    }

    @Test
    fun `failed unscaled retry on persistent solver restores equilibration for subsequent solves`() {
        val delta = 2.0.pow(-27)
        val trail = LpBoundTrail(
            assertNotNull(
                LpBuilder().apply {
                    val x = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
                    val y = addRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, cost = 0.0)
                    val z = addRealVar(0.0, 1.0, cost = 1.0)
                    addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.EQ, 1.0)
                    addRealRow(intArrayOf(x, y), doubleArrayOf(1.0 + delta, 1.0), Relation.EQ, 2.0)
                    addRealRow(intArrayOf(z), doubleArrayOf(1e6), Relation.LE, 1e6)
                }.build(Sense.MINIMIZE).authoritativeModel(),
            ),
        )
        val model = assertNotNull(trail.state.ownerWorkingModel())

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(numericalMode = true),
            numericalMode = true,
        ).use { solver ->
            assertNull(solver.solve())

            assertEquals(LpFloatTermination.NUMERICAL, solver.lastTermination)
            assertTrue(solver.scalingMetrics.applied)
            assertTrue(solver.scalingMetrics.fallbacks > 0)

            val fixedX = ExactLpSide(ExactLpNumber.of(1L shl 27))
            assertTrue(trail.assertBound(0, false, fixedX, 1L))
            assertTrue(trail.assertBound(0, true, fixedX, 2L))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))

            val recovered = assertNotNull(solver.resolveBounds())

            assertTrue(recovered.optimal)
            assertTrue(solver.scalingMetrics.applied)
            assertEquals(0.0, recovered.objective, 1e-6)
        }
    }
}
