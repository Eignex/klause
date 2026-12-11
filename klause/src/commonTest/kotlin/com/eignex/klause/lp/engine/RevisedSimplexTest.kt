package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RevisedSimplexTest {

    @Test
    fun `a cold start optimizes an upper open column capped by rows`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        val y = builder.addVar(0, 10)
        builder.addRow(intArrayOf(y), longArrayOf(1), Relation.GE, 1)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, -1), Relation.LE, 3)
        for (rhs in 20L..22L) builder.addRow(intArrayOf(y), longArrayOf(1), Relation.LE, rhs)
        val model = builder.build(Sense.MINIMIZE)

        val result = assertNotNull(RevisedSimplex(model).use { it.solve() })

        assertTrue(result.optimal)
        assertEquals(13.0, result.primal[x], 1e-9)
        assertEquals(-13.0, result.objective, 1e-9)
    }

    @Test
    fun `a cold start retains a recession direction for an improving upper open column`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        val y = builder.addOpenAboveVar(0)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, -1), Relation.LE, 1)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(model).use { solver ->
            repeat(2) {
                val result = solver.resolveBounds()

                assertNull(result)
                assertEquals(LpFloatTermination.UNBOUNDED_CANDIDATE, solver.lastTermination)
                val direction = assertNotNull(solver.floatRecession).direction
                assertTrue(direction[x] > 0.0 && direction[y] >= direction[x])
            }
        }
    }

    @Test
    fun `a cold start refutes contradictory rows over an improving upper open column`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        builder.addRow(intArrayOf(x), longArrayOf(1), Relation.GE, 14)
        builder.addRow(intArrayOf(x), longArrayOf(1), Relation.LE, 13)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(model).use { solver ->
            val result = solver.solve()

            assertNull(result)
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertNotNull(floatFarkasRay(model, assertNotNull(solver.infeasibleRay)))
        }
    }

    @Test
    fun `a cold start accounts for a costed logical in its reduced costs`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0)
        builder.addRow(intArrayOf(x), longArrayOf(1), Relation.LE, 13)
        val authority = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
        val objective = authority.objective.withCosts(listOf(ExactLpNumber.of(0L), ExactLpNumber.of(1L)))
        val model = assertNotNull(authority.withObjective(objective).toIntegerModel())

        val result = assertNotNull(RevisedSimplex(model).use { it.solve() })

        assertTrue(result.optimal)
        assertEquals(13.0, result.primal[x], 1e-9)
        assertEquals(0.0, result.objective, 1e-9)
    }

    @Test
    fun `a cold start repairs feasibility through an upper open column with a small phase one price`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        val y = builder.addOpenAboveVar(0)
        builder.addRow(intArrayOf(x), longArrayOf(1), Relation.GE, 2)
        builder.addRow(intArrayOf(x, y), longArrayOf(20_000_000, -1), Relation.LE, 20_000_000)
        builder.addRow(intArrayOf(x), longArrayOf(1), Relation.LE, 3)
        val model = builder.build(Sense.MINIMIZE)

        val result = assertNotNull(RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use {
            it.solve()
        })

        assertTrue(result.optimal)
        assertEquals(-3.0, result.objective, 1e-9)
        assertEquals(3.0, result.primal[x], 1e-9)
        assertTrue(result.primal[y] >= 40_000_000.0)
    }

    @Test
    fun `a cold start withholds the objective bound when feasibility repair exhausts the pivot budget`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        builder.addRow(intArrayOf(x), longArrayOf(1), Relation.GE, 1)
        builder.addRow(intArrayOf(x), longArrayOf(1), Relation.LE, 13)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(model, iterationLimit = 1).use { solver ->
            val result = solver.solve()

            assertNull(result)
            assertEquals(LpFloatTermination.PIVOTS, solver.lastTermination)
        }
    }

    @Test
    fun `a cold start can await more iterations between feasibility repair and optimization`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        builder.addRow(intArrayOf(x), longArrayOf(1), Relation.LE, 13)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(model).use { solver ->
            solver.openSolve(LpFloatAllowance(Long.MAX_VALUE, 1), retainFundingStop = true).use { cursor ->
                assertIs<LpSolveStep.Paused>(cursor.advance())
                assertTrue(solver.promoteSolve(LpFloatAllowance(Long.MAX_VALUE, 16)))
                val result = assertIs<LpSolveStep.Completed<FloatLpResult?>>(cursor.advance()).value

                assertEquals(13.0, assertNotNull(result).primal[x], 1e-9)
            }
        }
    }

    @Test
    fun `a cold start declines a refutation with a small eligible feasibility pivot`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        val y = builder.addOpenAboveVar(0)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, -1), Relation.GE, 2)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(2.0, -2.00000005), Relation.LE, 2.0)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = solver.solve()

            assertNull(result)
            assertEquals(LpFloatTermination.NUMERICAL, solver.lastTermination)
            assertNull(solver.infeasibleRay)
        }
    }

    @Test
    fun `a cold start declines a recession direction that violates a nearly parallel row`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        val y = builder.addOpenAboveVar(0)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, -1), Relation.LE, 0)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(-0.99999995, 1.0), Relation.LE, 1.0)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = solver.solve()

            assertNull(result)
            assertEquals(LpFloatTermination.NUMERICAL, solver.lastTermination)
            assertNull(solver.floatRecession)
        }
    }

    @Test
    fun `basis directional costs preserve source units and seated directions`() {
        for (sense in listOf(Sense.MINIMIZE, Sense.MAXIMIZE)) {
            for (upperSeated in listOf(false, true)) {
                for ((coefficient, objectiveScale) in listOf(2L to 1L, 2048L to 1L, 2L to 4L)) {
                    val sign = if (sense == Sense.MAXIMIZE) -1L else 1L
                    val builder = LpBuilder()
                    val x = builder.addVar(0, 2)
                    val down = builder.addVar(0, 1, cost = (if (upperSeated) -3L else 3L) * sign)
                    val up = builder.addVar(0, 1, cost = 5L * sign)
                    builder.addRow(intArrayOf(x, down, up),
                        longArrayOf(coefficient, if (upperSeated) -coefficient else coefficient, -coefficient),
                        Relation.EQ, if (upperSeated) -coefficient / 2 else coefficient / 2)
                    val trail = LpBoundTrail(assertNotNull(builder.build(sense).authoritativeModel()))
                    val objective = trail.state.model.objective
                    assertTrue(trail.replaceObjective(ExactLpObjective(List(objective.size) { objective.cost(it) },
                        scale = ExactLpNumber.of(objectiveScale), externalConstant = ExactLpNumber.of(1L shl 60))))
                    val model = assertNotNull(trail.state.ownerWorkingModel())
                    RevisedSimplex(model).use { solver ->
                        val optimum = assertNotNull(solver.solve())
                        assertEquals(0.5, optimum.primal[x], 1e-8)
                        var work = 0L

                        val costs = assertNotNull(solver.directionalCosts(model, intArrayOf(x), 100_000L,
                            ExecutionControl.Never) { work += it })

                        assertEquals(3.0 / objectiveScale, assertNotNull(costs.single()).down, 1e-7)
                        assertEquals(5.0 / objectiveScale, assertNotNull(costs.single()).up, 1e-7)
                        assertTrue(work in 1L..100_000L)
                    }
                }
            }
        }
    }

    @Test
    fun `paired basis costs reuse nonbasic pricing work`() {
        for (exact in listOf(false, true)) {
            val builder = LpBuilder()
            val variables = Array(4) { block ->
                intArrayOf(builder.addVar(0, 2), builder.addVar(0, 1, cost = 3L + block),
                    builder.addVar(0, 1, cost = 5L + block))
            }
            val columns = variables.flatMap { it.asList() }.toIntArray()
            for (row in variables.indices) {
                builder.addRow(columns, LongArray(columns.size) { term ->
                    (if (term / 3 == row) 4L else 2L) * (if (term % 3 == 2) -1L else 1L)
                }, Relation.EQ, 5L)
            }
            val built = builder.build(Sense.MINIMIZE)
            val model = if (exact) {
                assertNotNull(LpExactState(assertNotNull(built.authoritativeModel())).ownerWorkingModel())
            } else built
            RevisedSimplex(model).use { solver ->
                assertNotNull(solver.solve())
                var independentWork = 0L
                val independent = variables.take(2).map { variable ->
                    assertNotNull(solver.directionalCosts(model, intArrayOf(variable[0]), 100_000L,
                        ExecutionControl.Never) { independentWork += it }).single()
                }
                var pairedWork = 0L

                val together = assertNotNull(solver.directionalCosts(model,
                    intArrayOf(variables[0][0], variables[1][0]), independentWork - 1L,
                    ExecutionControl.Never) { pairedWork += it })

                assertEquals(independent.size, together.size)
                for (index in together.indices) {
                    val expected = assertNotNull(independent[index])
                    val actual = assertNotNull(together[index])
                    assertEquals(expected.down, actual.down, 1e-7)
                    assertEquals(expected.up, actual.up, 1e-7)
                }
                assertTrue(pairedWork in 1L until independentWork)
            }
        }
    }

    @Test
    fun `two basis columns require their combined analysis allowance`() {
        for (exact in listOf(false, true)) {
            val builder = LpBuilder()
            val columns = IntArray(2)
            for ((index, costs) in listOf(3L to 5L, 7L to 11L).withIndex()) {
                val x = builder.addVar(0, 2)
                columns[index] = x
                val down = builder.addVar(0, 1, cost = costs.first)
                val up = builder.addVar(0, 1, cost = costs.second)
                builder.addRow(intArrayOf(x, down, up), longArrayOf(2, 2, -2), Relation.EQ, 1)
            }
            val built = builder.build(Sense.MINIMIZE)
            val model = if (exact) {
                assertNotNull(LpExactState(assertNotNull(built.authoritativeModel())).ownerWorkingModel())
            } else built
            RevisedSimplex(model).use { solver ->
                assertNotNull(solver.solve())
                var work = 0L
                val costs = assertNotNull(solver.directionalCosts(model, columns, 100_000L,
                    ExecutionControl.Never) { work += it })
                assertEquals(3.0, assertNotNull(costs[0]).down, 1e-7)
                assertEquals(5.0, assertNotNull(costs[0]).up, 1e-7)
                assertEquals(7.0, assertNotNull(costs[1]).down, 1e-7)
                assertEquals(11.0, assertNotNull(costs[1]).up, 1e-7)
                assertTrue(work in 1L..100_000L)
                val required = work
                work = 0L

                val unavailable = solver.directionalCosts(model, columns, required - 1L,
                    ExecutionControl.Never) { work += it }

                assertNull(unavailable)
                assertEquals(0L, work)
            }
        }
    }

    @Test
    fun `unavailable basis estimates spend no analysis allowance`() {
        for (decline in listOf("unfunded", "cancelled", "stale", "closed", "zero", "too-many")) {
            val model = halfIntegralModel()
            RevisedSimplex(model).use { solver ->
                assertNotNull(solver.solve())
                if (decline == "closed") solver.close()
                var work = 0L
                val columns = if (decline == "too-many") intArrayOf(0, 1, 2) else intArrayOf(0)

                val costs = solver.directionalCosts(if (decline == "stale") halfIntegralModel() else model,
                    columns, when (decline) {
                        "unfunded" -> 1L
                        "zero" -> 0L
                        else -> 100_000L
                    },
                    ExecutionControl { decline == "cancelled" }) { work += it }

                assertNull(costs, decline)
                assertEquals(0L, work, decline)
            }
        }
    }

    @Test
    fun `basis estimates preserve the retained optimum and solve metrics`() {
        val model = halfIntegralModel()
        RevisedSimplex(model).use { solver ->
            val optimum = assertNotNull(solver.solve())
            val metrics = solver.lastMetrics
            val basis = assertNotNull(solver.retainedBasis())

            solver.directionalCosts(model, intArrayOf(0), 100_000L, ExecutionControl.Never) { assertTrue(it > 0L) }

            assertEquals(metrics, solver.lastMetrics)
            assertEquals(basis.basicVars.toList(), solver.retainedBasis()?.basicVars?.toList())
            assertEquals(basis.status.toList(), solver.retainedBasis()?.status?.toList())
            assertEquals(optimum.objective, solver.resolveBounds()?.objective)
        }
    }

    @Test
    fun `zero right hand sides should fit an allowance for factorization and setup`() {
        for (size in listOf(2, 8)) {
            val model = LpBuilder().apply {
                repeat(size) {
                    val variable = addVar(0L, 1L)
                    addRow(intArrayOf(variable), longArrayOf(1L), Relation.EQ, 0L)
                }
            }.build(Sense.MINIMIZE)
            val allowance = 2L * size + 1L

            RevisedSimplex(model, workLimit = allowance).use { solver ->
                val result = assertNotNull(solver.solve())

                assertTrue(result.optimal, "size=$size termination=${solver.lastTermination}")
                assertTrue(result.primal.all { it == 0.0 })
                assertTrue(solver.lastMetrics.workOps in 1L..allowance,
                    "size=$size work=${solver.lastMetrics.workOps} allowance=$allowance")
            }
        }
    }

    @Test
    fun `sliced solves should preserve the numerical path and certified result`() {
        for (original in listOf(coverModel(), infeasibleModel(), halfIntegralModel())) {
            val model = assertNotNull(LpExactState(assertNotNull(original.authoritativeModel())).ownerWorkingModel())
            RevisedSimplex(model).use { cold ->
                val expected = cold.solve()
                val expectedMetrics = cold.lastMetrics
                val proof = certifyLpResult(model, cold, expected)
                RevisedSimplex(model).use { sliced ->
                    sliced.openSolve().use { cursor ->
                        var step = cursor.advance(1L)
                        var pauses = 0
                        while (step is LpSolveStep.Paused && pauses < 64) {
                            pauses++
                            assertNull(sliced.solvedExactState)
                            step = cursor.advance(1L)
                        }
                        val result = assertIs<LpSolveStep.Completed<FloatLpResult?>>(step).value

                        assertTrue(pauses > 0)
                        assertEquals(expected?.objective, result?.objective)
                        assertEquals(expected?.primal?.toList(), result?.primal?.toList())
                        assertEquals(expectedMetrics.pivots, sliced.lastMetrics.pivots)
                        assertEquals(expectedMetrics.workOps, sliced.lastMetrics.workOps)
                        assertEquals(
                            expectedMetrics.initialRefactorizations,
                            sliced.lastMetrics.initialRefactorizations,
                        )
                        assertEquals(
                            expectedMetrics.updateLimitRefactorizations,
                            sliced.lastMetrics.updateLimitRefactorizations,
                        )
                        assertEquals(proof.verdict, certifyLpResult(model, sliced, result).verdict)
                    }
                }
            }
        }
    }

    @Test
    fun `resuming a cursor should preserve the invocation work limit`() {
        val model = halfIntegralModel()
        val limit = RevisedSimplex(model).use { owner ->
            owner.openSolve().use { cursor ->
                assertIs<LpSolveStep.Paused>(cursor.advance(shouldPause = { true }))
                owner.currentWork
            }
        }
        assertTrue(limit > 0L)
        RevisedSimplex(model, workLimit = limit).use { uninterrupted ->
            val expected = uninterrupted.solve()
            RevisedSimplex(model, workLimit = limit).use { sliced ->
                sliced.openSolve().use { cursor ->
                    assertIs<LpSolveStep.Paused>(cursor.advance(shouldPause = { true }))

                    val result = assertIs<LpSolveStep.Completed<FloatLpResult?>>(cursor.advance()).value

                    assertEquals(expected?.objective, result?.objective)
                    assertEquals(expected?.primal?.toList(), result?.primal?.toList())
                    assertEquals(LpFloatTermination.WORK, sliced.lastTermination)
                    assertEquals(uninterrupted.lastMetrics.workOps, sliced.lastMetrics.workOps)
                    assertEquals(uninterrupted.lastMetrics.pivots, sliced.lastMetrics.pivots)
                }
            }
        }
    }

    @Test
    fun `closing an unopened cursor should release the solve exclusion`() {
        RevisedSimplex(halfIntegralModel()).use { solver ->
            val cursor = solver.openSolve()

            cursor.close()
            val result = assertNotNull(solver.solve())

            assertEquals(1.5, result.primal.single(), 1e-9)
        }
    }

    @Test
    fun `cancellation during a pause should publish no numerical result`() {
        var cancelled = false
        RevisedSimplex(halfIntegralModel(), cancellation = ExecutionControl { cancelled }).use { solver ->
            solver.openSolve().use { cursor ->
                assertIs<LpSolveStep.Paused>(cursor.advance(shouldPause = { true }))

                cancelled = true
                val step = assertIs<LpSolveStep.Completed<FloatLpResult?>>(cursor.advance())

                assertNull(step.value)
                assertEquals(LpFloatTermination.CANCELLED, solver.lastTermination)
                assertNull(solver.solvedExactState)
            }
        }
    }

    @Test
    fun `gated resolve should match a fresh solve of the enforced submodel`() {
        val uppers = longArrayOf(7, 7, 7)
        val rowCoeffs = arrayOf(
            longArrayOf(1, 1, 0),
            longArrayOf(-1, 0, 0),
            longArrayOf(1, 0, 0),
            longArrayOf(0, -1, -1),
        )
        val rowRhs = longArrayOf(4, -3, 1, -9)
        val persistent = RevisedSimplex(zeroCostModel(uppers, rowCoeffs, rowRhs, BooleanArray(4) { true }))
        val masks = listOf(
            booleanArrayOf(true, true, true, true),
            booleanArrayOf(true, true, false, true),
            booleanArrayOf(true, false, false, true),
            booleanArrayOf(false, true, true, false),
            booleanArrayOf(false, false, false, false),
            booleanArrayOf(true, true, false, false),
        )

        val outcomes = masks.map { mask ->
            val gated = persistent.resolveGated(mask.copyOf()) != null
            val fresh = RevisedSimplex(zeroCostModel(uppers, rowCoeffs, rowRhs, mask)).solve() != null
            gated to fresh
        }

        assertEquals(listOf(false, false, true, false, true, true).map { it to it }, outcomes)
    }

    @Test
    fun `gomory cuts should separate a fractional optimum without cutting integer points`() {
        val simplex = RevisedSimplex(halfIntegralModel())
        assertEquals(1.5, requireNotNull(simplex.solve()).primal[0], 1e-9)

        val cuts = simplex.tableauCuts(TableauCutRequest(8, 0)).gomory

        assertTrue(cuts.isNotEmpty())
        assertKeepsIntegerPoints(cuts)
    }

    @Test
    fun `mir cuts should separate a fractional optimum without cutting integer points`() {
        val simplex = RevisedSimplex(halfIntegralModel())
        assertEquals(1.5, requireNotNull(simplex.solve()).primal[0], 1e-9)

        val cuts = simplex.tableauCuts(TableauCutRequest(0, 8)).mir

        assertTrue(cuts.isNotEmpty())
        assertKeepsIntegerPoints(cuts)
    }

    @Test
    fun `failing live factors should fall back to a fresh factorization of the optimum`() {
        val model = halfIntegralModel()
        var failTranspose = false
        val simplex = RevisedSimplex(model, basisSolverFactory = { matrix ->
            val delegate = KotlinBasisSolver(matrix)
            object : BasisSolver by delegate {
                override fun btran(x: IndexedVector, expectedDensity: Double) {
                    if (failTranspose) throw BasisArithmeticException("stale factors")
                    delegate.btran(x, expectedDensity)
                }
            }
        })
        val result = assertNotNull(simplex.solve())
        val request = TableauCutRequest(8, 8)
        val fresh = integerTableauCuts(model, result.basis, result.primal, request)
        failTranspose = true

        val cuts = simplex.tableauCuts(request)

        assertEquals(1, cuts.metrics.factorizations)
        assertEquals(fresh.gomory.map { it.key() }, cuts.gomory.map { it.key() })
        assertEquals(fresh.mir.map { it.key() }, cuts.mir.map { it.key() })
    }

    @Test
    fun `deferred diagnostics should retain scaled source arithmetic validation`() {
        val model = LpBuilder().apply {
            val x = addVar(0L, 2L, cost = -1L)
            addRow(intArrayOf(x), longArrayOf(1_000_000L), Relation.LE, 1_500_000L)
        }.build(Sense.MINIMIZE)

        RevisedSimplex(model).use { solver ->
            solver.deferUnscaledSourceDiagnostics()
            val result = assertNotNull(solver.solve())

            assertEquals(1.5, result.primal.single(), 1e-9)
            assertTrue(solver.scalingMetrics.applied)
            assertEquals(1L, solver.lastMetrics.sourceResidualCalls)
            assertEquals(1L, solver.lastMetrics.sourceResidualScaledCalls)
        }
    }

    @Test
    fun `a persistent reused basis should record a warm attempt before its hit`() {
        val b = LpBuilder()
        val x = b.addVar(0L, 4L, cost = 1L)
        val y = b.addVar(0L, 4L, cost = 2L)
        b.addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.GE, 3L)
        val solver = newPersistentLpSolver(b.build(Sense.MINIMIZE))

        assertNotNull(solver.resolveBounds())
        assertEquals(1, solver.lastMetrics.warmAttempts)
        assertEquals(0, solver.lastMetrics.warmHits)
        assertNotNull(solver.resolveBounds())

        assertEquals(1, solver.lastMetrics.warmAttempts)
        assertEquals(1, solver.lastMetrics.warmHits)
    }

    @Test
    fun `a solve that returns no result should still report the cost it spent`() {
        val simplex = RevisedSimplex(infeasibleModel())

        assertNull(simplex.solve(null))

        assertTrue(simplex.lastPivots > 0)
        assertTrue(simplex.lastRefactorizations > 0)
    }

    @Test
    fun `a primal solve should clear the prior infeasibility artifacts`() {
        val simplex = RevisedSimplex(infeasibleModel())
        assertNull(simplex.solve())
        assertNotNull(simplex.infeasibleRay)

        simplex.solvePrimal()

        assertNull(simplex.infeasibleRay)
        assertNull(simplex.infeasibleBasis)
        assertEquals(-1, simplex.infeasibleRow)
    }

    @Test
    fun `complete child values remain available after a bound only parent iterate`() {
        val model = assertNotNull(LpExactState(assertNotNull(coverModel().authoritativeModel())).ownerWorkingModel())
        RevisedSimplex(model).use { owner ->
            val point = owner.openSolve(LpFloatAllowance(1_000_000L, 1)).use { cursor ->
                assertNotNull(assertIs<LpSolveStep.Completed<FloatLpResult?>>(cursor.advance()).value)
            }
            assertFalse(point.optimal)
            val metrics = owner.lastMetrics
            var completed = 0
            var work = 0L

            val values = owner.directionalValues(LpProbeSource(model, point.basis), intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl.Never) {
                completed += it.completed
                work += it.work
            }

            assertNotNull(values)
            assertEquals(listOf(LpDirectionalValues(8.0, 8.0), LpDirectionalValues(8.0, 8.0)), values)
            assertEquals(4, completed)
            assertTrue(work in 1L..1_000_000L)
            assertEquals(metrics, owner.lastMetrics)
            assertNull(owner.directionalGains(model, intArrayOf(0, 1), longArrayOf(0, 0),
                1_000_000L, ExecutionControl.Never) {})
        }
    }

    @Test
    fun `a solve stopped at its pivot budget should still bound the optimum from below`() {
        val full = assertNotNull(RevisedSimplex(coverModel()).solve(null))
        assertTrue(full.pivots >= 2, "fixture must cost more than one pivot to cap meaningfully")

        val capped = assertNotNull(RevisedSimplex(coverModel(), iterationLimit = 1).solve(null))

        assertTrue(capped.pivots < full.pivots)
        assertTrue(capped.objective <= full.objective + 1e-9)
    }

    @Test
    fun `a solve stopped at its pivot budget should not claim an optimum`() {
        val full = assertNotNull(RevisedSimplex(coverModel()).solve(null))

        val capped = assertNotNull(RevisedSimplex(coverModel(), iterationLimit = 1).solve(null))

        assertTrue(full.optimal)
        assertFalse(capped.optimal)
    }

    @Test
    fun `a work limited exact dual solve should return a bound only result`() {
        val model = assertNotNull(LpExactState(assertNotNull(coverModel().authoritativeModel())).ownerWorkingModel())

        val capped = RevisedSimplex(model, workLimit = 60, iterationLimit = 10).use { it.solve(null) }

        assertFalse(assertNotNull(capped).optimal)
    }

    @Test
    fun `triangular crash should reach the certified cold optimum with fewer pivots`() {
        val builder = LpBuilder()
        repeat(8) {
            val column = builder.addVar(0L, 10L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.GE, 1L)
        }
        val objective = builder.addVar(0L, 4L, cost = 1L)
        val model = builder.build(Sense.MINIMIZE)
        val crash = assertNotNull(triangularCrashBasis(model).basis)

        val cold = assertNotNull(RevisedSimplex(model).solve())
        val crashed = assertNotNull(RevisedSimplex(model).solve(crash))

        assertEquals(cold.objective, crashed.objective, 1e-9)
        assertEquals(0.0, crashed.primal[objective], 1e-9)
        assertTrue(crashed.pivots < cold.pivots, "crash ${crashed.pivots}, cold ${cold.pivots}")
        assertTrue(crashed.warmStarted)
    }

    @Test
    fun `a deferred logical opening should preserve its pivot order for the structural factor`() {
        val source = LpBuilder().apply {
            repeat(8) {
                val x = addVar(0L, 10L)
                addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
            }
            addVar(0L, 4L, cost = 1L)
        }.build(Sense.MINIMIZE)

        val state = LpExactState(assertNotNull(source.authoritativeModel()))
        val working = assertNotNull(state.ownerWorkingModel())
        RevisedSimplex(working, pricing = LpPricingOptions(crashViolatedLogicals = true)).use { solver ->
            assertNotNull(solver.prepareLogicalOpening(ExecutionControl.Never))

            assertTrue(assertNotNull(solver.resolveBounds()).optimal)

            assertEquals(1L, assertNotNull(solver.probeBasisBuild()).reusedOrders)
        }
    }

    @Test
    fun `singular and malformed hints should fall back to a valid cold basis`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 3L, cost = 1L)
        val y = builder.addVar(0L, 3L)
        builder.addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(x, y), longArrayOf(2L, 2L), Relation.GE, 2L)
        val model = builder.build(Sense.MINIMIZE)
        val statuses = Array(model.numVars) { VarStatus.AT_LOWER }
        statuses[x] = VarStatus.BASIC
        statuses[y] = VarStatus.BASIC

        val result = assertNotNull(RevisedSimplex(model).solve(Basis(intArrayOf(x, y), statuses)))

        val cold = assertNotNull(RevisedSimplex(model).solve())
        assertEquals(cold.objective, result.objective, 1e-9)
        assertTrue(result.warmStarted)
    }

    private fun halfIntegralModel(): LpModel {
        val b = LpBuilder()
        val x = b.addVar(0, 5, cost = 1)
        b.addRow(mapOf(x to 2L), Relation.LE, 3)
        return b.build(Sense.MAXIMIZE)
    }

    private fun assertKeepsIntegerPoints(cuts: List<Cut>) {
        for (xi in 0..1) {
            for (cut in cuts) {
                val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * xi }
                assertTrue(lhs >= cut.rhs, "x=$xi violates a cut")
            }
        }
    }

    private fun infeasibleModel(): LpModel {
        val b = LpBuilder()
        val x = b.addVar(0L, 5L, cost = 1L)
        val y = b.addVar(0L, 5L, cost = 1L)
        b.addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.GE, 8L)
        b.addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.LE, 7L)
        return b.build(Sense.MINIMIZE)
    }

    private fun coverModel(): LpModel {
        val b = LpBuilder()
        val x1 = b.addVar(0L, 10L, cost = 1L)
        val x2 = b.addVar(0L, 10L, cost = 1L)
        val x3 = b.addVar(0L, 10L, cost = 1L)
        val x4 = b.addVar(0L, 10L, cost = 1L)
        b.addRow(intArrayOf(x1, x2), longArrayOf(1L, 1L), Relation.GE, 3L)
        b.addRow(intArrayOf(x2, x3), longArrayOf(1L, 1L), Relation.GE, 4L)
        b.addRow(intArrayOf(x3, x4), longArrayOf(1L, 1L), Relation.GE, 5L)
        b.addRow(intArrayOf(x1, x4), longArrayOf(1L, 1L), Relation.GE, 2L)
        return b.build(Sense.MINIMIZE)
    }

    private fun zeroCostModel(
        uppers: LongArray,
        rowCoeffs: Array<LongArray>,
        rowRhs: LongArray,
        keep: BooleanArray,
    ): LpModel {
        val b = LpBuilder()
        for (u in uppers) b.addVar(0L, u)
        val cols = IntArray(uppers.size) { it }
        for (i in rowCoeffs.indices) {
            if (keep[i]) b.addRow(cols, rowCoeffs[i], Relation.LE, rowRhs[i])
        }
        return b.build(Sense.MINIMIZE)
    }
}
