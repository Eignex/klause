package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RevisedSimplexObjectiveWarmStartTest {
    @Test
    fun `a basis kept from an infeasible repair should be priced before reporting an optimum`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        val y = builder.addOpenAboveVar(0)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, -1), Relation.EQ, 1)
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        RevisedSimplex(assertNotNull(trail.state.toWorkingModel())).use { solver ->
            assertNull(solver.solvePrimal())
            assertTrue(trail.push())
            assertTrue(trail.assertBound(x, true, ExactLpSide(ExactLpNumber.of(0L)), 0L))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
            assertNull(solver.resolveBounds())
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertTrue(trail.pop(0))
            assertTrue(trail.assertBound(x, true, ExactLpSide(ExactLpNumber.of(3L)), 1L))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))

            val result = assertNotNull(solver.resolveBounds())

            assertEquals(-3.0, result.objective)
            assertEquals(2.0, result.primal[y])
        }
    }

    @Test
    fun `unbounded objective candidates should reuse feasible factors after objective adoption`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        val y = builder.addOpenAboveVar(0)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, -1), Relation.EQ, 1)
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        RevisedSimplex(assertNotNull(trail.state.toWorkingModel())).use { solver ->
            assertNull(solver.solvePrimal())
            assertEquals(LpFloatTermination.UNBOUNDED_CANDIDATE, solver.lastTermination)
            assertTrue(trail.replaceObjective(ExactLpObjective(listOf(one, zero, zero))))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))

            val result = assertNotNull(solver.resolveBounds())

            assertEquals(1.0, result.objective)
            assertEquals(1, solver.lastMetrics.objectiveWarmHits)
            assertEquals(0, result.refactorizations)
            assertEquals(
                BigFraction.ONE,
                certifyLpResult(assertNotNull(trail.state.toWorkingModel()), solver, result).lowerBound,
            )
        }
    }

    @Test
    fun `bounding an unbounded objective should repair its primal basis before reporting an optimum`() {
        val builder = LpBuilder()
        val x = builder.addOpenAboveVar(0, cost = -1)
        val y = builder.addOpenAboveVar(0)
        builder.addRow(intArrayOf(x, y), longArrayOf(1, -1), Relation.EQ, 1)
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        RevisedSimplex(assertNotNull(trail.state.toWorkingModel())).use { solver ->
            assertNull(solver.solvePrimal())
            assertTrue(trail.assertBound(x, true, ExactLpSide(ExactLpNumber.of(3L)), 0L))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))

            val result = assertNotNull(solver.resolveBounds())

            assertEquals(-3.0, result.objective)
            assertEquals(3.0, result.primal[x])
            assertEquals(2.0, result.primal[y])
            assertEquals(
                BigFraction.ofLong(-3L),
                certifyLpResult(assertNotNull(trail.state.toWorkingModel()), solver, result).lowerBound,
            )
        }
    }

    @Test
    fun `mixed seats should retain exact bounds and costs through repeated objective changes`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val three = ExactLpNumber.of(3L)
        val exact = ExactLpModel(
            List(4) { listOf(ExactLpEntry(0, one)) },
            listOf(ExactLpNumber.of(10L)),
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(three))),
                ExactLpColumn(ExactLpBounds(upper = ExactLpSide(ExactLpNumber.of(-1L)))),
                ExactLpColumn(ExactLpBounds()),
                ExactLpColumn(ExactLpBounds(ExactLpSide(three), ExactLpSide(three))),
                ExactLpColumn(ExactLpBounds()),
            ),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(one, ExactLpNumber.of(-1L), zero, one, zero)),
        )
        val state = LpExactState(exact)
        val trail = LpBoundTrail(state)
        val solver = RevisedSimplex(assertNotNull(state.toWorkingModel()))
        repeat(4) { index ->
            val cost = if (index % 2 == 0) one else ExactLpNumber.of(-1L)
            assertTrue(trail.replaceObjective(ExactLpObjective(listOf(cost, ExactLpNumber.of(-1L), zero, one, zero))))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))

            val result = assertNotNull(solver.resolveBounds())

            assertEquals(listOf(if (index % 2 == 0) 0.0 else 3.0, -1.0, 0.0, 3.0), result.primal.take(4))
            assertEquals(
                BigFraction.ofLong(if (index % 2 == 0) 4L else 1L),
                certifyLpResult(assertNotNull(trail.state.toWorkingModel()), solver, result).lowerBound,
            )
        }
        solver.close()
    }

    private val zero = ExactLpNumber.of(0L)
    private val one = ExactLpNumber.of(1L)
    private val four = ExactLpNumber.of(4L)

    private fun state(cost: ExactLpNumber = one): LpExactState = LpExactState(
        ExactLpModel(
            listOf(listOf(ExactLpEntry(0, one))),
            listOf(one),
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(four))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(cost, zero)),
        ),
    )

    @Test
    fun `objective replacement should reuse a feasible basis through the primal pass`() {
        val source = state()
        LpScopedSolver(source).use { owner ->
            assertEquals(BigFraction.ZERO, assertNotNull(owner.solve()).lowerBound)

            assertTrue(owner.replaceObjective(ExactLpObjective(listOf(ExactLpNumber.of(-1L), zero)), source))
            val replaced = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(-1L), replaced.lowerBound)
            assertEquals(listOf(BigFraction.ONE), replaced.exactPrimal)
            assertEquals(1, owner.lastMetrics.objectiveWarmAttempts)
            assertEquals(1, owner.lastMetrics.objectiveWarmHits)
            assertEquals(0, owner.lastMetrics.objectiveWarmRepairs)
            assertEquals(0, owner.lastMetrics.primalRefactorizations)
        }
    }

    @Test
    fun `a truncated infeasible hint should run phase one before the new objective`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 4L, cost = -1L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 3L)
        val model = builder.build(Sense.MINIMIZE)
        val slack = model.slackCol(0)
        val statuses = Array(model.numVars) { VarStatus.AT_LOWER }
        statuses[slack] = VarStatus.BASIC

        val result = assertNotNull(RevisedSimplex(model).solve(Basis(intArrayOf(slack), statuses)))

        assertEquals(-4.0, result.objective, 1e-9)
        assertTrue(result.pivots > 0)
    }

    @Test
    fun `simultaneous objective and bound changes should use bounded primal repair`() {
        val source = state()
        LpScopedSolver(source).use { owner ->
            assertNotNull(owner.solve())
            assertTrue(owner.replaceObjective(ExactLpObjective(listOf(ExactLpNumber.of(-1L), zero))))
            assertTrue(owner.assertBound(0, false, ExactLpSide(ExactLpNumber.ofIeee(0.5)), 0L))

            val result = assertNotNull(owner.solve())

            assertEquals(BigFraction.ofLong(-1L), result.lowerBound)
            assertEquals(1, owner.lastMetrics.objectiveWarmAttempts)
            assertEquals(1, owner.lastMetrics.objectiveWarmRepairs)
        }
    }

    @Test
    fun `suspending primal repair and objective iteration should retain the numerical path`() {
        val source = state(ExactLpNumber.of(-1L))
        val model = assertNotNull(source.toWorkingModel())
        val trail = LpBoundTrail(source)
        RevisedSimplex(model).use { uninterrupted ->
            RevisedSimplex(model).use { sliced ->
                assertNotNull(uninterrupted.solve())
                assertNotNull(sliced.solve())
                assertTrue(trail.replaceObjective(ExactLpObjective(listOf(one, zero))))
                assertTrue(trail.assertBound(0, true, ExactLpSide(ExactLpNumber.ofIeee(0.5)), 0L))
                assertTrue(uninterrupted.adopt(trail.state, ExecutionControl.Never))
                assertTrue(sliced.adopt(trail.state, ExecutionControl.Never))
                val expected = assertNotNull(uninterrupted.resolveBounds())
                sliced.enableProgressTrace()

                sliced.openSolve().use { cursor ->
                    var step = cursor.advance(1L)
                    var pauses = 0
                    while (step is LpSolveStep.Paused && pauses < 64) {
                        pauses++
                        assertNull(sliced.solvedExactState)
                        step = cursor.advance(1L)
                    }
                    val result = assertNotNull(assertIs<LpSolveStep.Completed<FloatLpResult?>>(step).value)

                    assertTrue(pauses > 0)
                    val phases = assertNotNull(sliced.progressTrace).samples.map { it.phase }
                    assertTrue(SimplexPhase.PRIMAL_FEASIBILITY in phases)
                    assertTrue(SimplexPhase.PRIMAL_OBJECTIVE in phases)
                    assertEquals(expected.objective, result.objective)
                    assertEquals(expected.primal.toList(), result.primal.toList())
                    assertEquals(uninterrupted.lastMetrics.pivots, sliced.lastMetrics.pivots)
                    assertEquals(uninterrupted.lastMetrics.workOps, sliced.lastMetrics.workOps)
                }
            }
        }
    }

    @Test
    fun `primal repair should honor cancellation and work limits`() {
        val builder = LpBuilder()
        repeat(16) {
            val column = builder.addVar(0L, 2L, cost = -1L)
            builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.LE, 1L)
        }
        val model = builder.build(Sense.MINIMIZE)

        val cancelled = RevisedSimplex(model, cancellation = ExecutionControl { true }).solvePrimal()
        val exhausted = RevisedSimplex(model, workLimit = 1L).solvePrimal()

        assertNull(cancelled)
        assertNull(exhausted)
    }
}
