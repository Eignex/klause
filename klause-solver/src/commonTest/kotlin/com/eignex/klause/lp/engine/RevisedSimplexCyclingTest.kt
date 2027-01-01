package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkStep
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RevisedSimplexCyclingTest {
    private val model = LpBuilder().apply {
        for (cost in longArrayOf(-10, 57, 9, 24)) addVar(0L, 1000L, cost = cost)
        addRealRow(intArrayOf(0, 1, 2, 3), doubleArrayOf(0.5, -5.5, -2.5, 9.0), Relation.LE, 0.0)
        addRealRow(intArrayOf(0, 1, 2, 3), doubleArrayOf(0.5, -1.5, -0.5, 1.0), Relation.LE, 0.0)
        addRow(intArrayOf(0), longArrayOf(1), Relation.LE, 1L)
    }.build(Sense.MINIMIZE)

    private fun degenerateSetPartitioning(
        rows: Int = 36,
        cols: Int = 160,
        width: Int = 4,
        seed: Long = 1L,
        maxTotalSelected: Long? = null,
    ): LpModel {
        var state = seed
        fun nextInt(bound: Int): Int {
            state = state * 6364136223846793005L + 1442695040888963407L
            return (((state ushr 33).toInt()) and Int.MAX_VALUE) % bound
        }
        val builder = LpBuilder()
        val rowCols = Array(rows) { ArrayList<Int>() }
        var col = 0
        var r = 0
        while (r < rows) {
            builder.addVar(0L, 1L, cost = 1L)
            for (k in 0 until minOf(width, rows - r)) rowCols[r + k].add(col)
            r += width
            col++
        }
        val picked = BooleanArray(rows)
        while (col < cols) {
            builder.addVar(0L, 1L, cost = 1L)
            picked.fill(false)
            var count = 0
            while (count < width) {
                val idx = nextInt(rows)
                if (!picked[idx]) {
                    picked[idx] = true
                    rowCols[idx].add(col)
                    count++
                }
            }
            col++
        }
        for (i in 0 until rows) {
            val indices = rowCols[i].toIntArray()
            builder.addRow(indices, LongArray(indices.size) { 1L }, Relation.EQ, 1L)
        }
        if (maxTotalSelected != null) {
            builder.addRow(IntArray(cols) { it }, LongArray(cols) { 1L }, Relation.LE, maxTotalSelected)
        }
        val authoritative = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
        return assertNotNull(LpExactState(authoritative).toWorkingModel())
    }

    @Test
    fun `stall recovery should reach the source optimum from cold and objective warm starts`() {
        val exact = assertNotNull(model.authoritativeModel())
        for (warm in listOf(false, true)) {
            val initial = if (warm) {
                exact.copy(objective = ExactLpObjective(List(exact.numVars) { ExactLpNumber.of(0L) }))
            } else {
                exact
            }
            val trail = LpBoundTrail(LpExactState(initial))
            RevisedSimplex(
                assertNotNull(trail.state.toWorkingModel()),
                iterationLimit = 96,
                scalingOptions = LpScalingOptions(enabled = false),
            ).use { solver ->
                if (warm) {
                    assertNotNull(solver.solve())
                    assertTrue(trail.replaceObjective(exact.objective))
                    assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
                }

                val result = assertNotNull(if (warm) solver.resolveBounds() else solver.solvePrimal())
                val certified = verifyExactBasis(assertNotNull(trail.state.toWorkingModel()), result.basis)

                assertTrue(solver.lastNumericalMetrics.primalBlandEntries > 0)
                assertEquals(if (warm) 1 else 0, solver.lastMetrics.objectiveWarmHits)
                assertTrue(certified.complementary)
                assertEquals(listOf(1L, 0L, 1L, 0L).map(BigFraction::ofLong), certified.witness?.primal)
                // The second row's slack gives c*x = -x0 + 30*x1 + 42*x3 + 18*s1 >= -1.
                assertEquals(BigFraction.MINUS_ONE, certified.bound?.value)
            }
        }
    }

    @Test
    fun `cyclic primal pivots should not replenish the iteration allowance`() {
        for (limit in listOf(6, 64)) {
            RevisedSimplex(
                model,
                iterationLimit = limit,
                scalingOptions = LpScalingOptions(enabled = false),
            ).use { solver ->
                val result = solver.solvePrimal()

                assertNull(result)
                assertEquals(limit, solver.lastPivots)
            }
        }
    }

    @Test
    fun `cancellation during a primal cycle should withhold the exact state`() {
        val working = model.authorityWorkingModel()
        lateinit var solver: RevisedSimplex
        solver = RevisedSimplex(
            working,
            cancellation = ExecutionControl { solver.lastPivots >= 6 },
            scalingOptions = LpScalingOptions(enabled = false),
        )
        solver.use {
            val result = solver.solvePrimal()

            assertNull(result)
            assertTrue(solver.lastPivots >= 6)
            assertNull(solver.solvedExactState)
            assertNull(solver.infeasibleRay)
        }
    }

    @Test
    fun `dual stall recovery should reach the certified optimum on a degenerate set partitioning lp`() {
        val lp = degenerateSetPartitioning()
        RevisedSimplex(lp, iterationLimit = 400).use { solver ->
            val result = assertNotNull(solver.solve())
            val certified = certifyLpResult(lp, solver, result)

            assertTrue(solver.lastNumericalMetrics.dualPerturbations >= 1)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(BigFraction.ofLong(9L), certified.lowerBound)
        }
    }

    @Test
    fun `suspending a perturbed dual solve should match the uninterrupted optimum`() {
        val lp = degenerateSetPartitioning()
        RevisedSimplex(lp).use { uninterrupted ->
            val expected = assertNotNull(uninterrupted.solve())
            RevisedSimplex(lp).use { sliced ->
                sliced.openSolve().use { cursor ->
                    var step = cursor.advance(10_000L)
                    var pauses = 0
                    while (step is WorkStep.Paused && pauses < 256) {
                        pauses++
                        assertNull(sliced.solvedExactState)
                        assertNull(sliced.infeasibleRay)
                        step = cursor.advance(10_000L)
                    }
                    val result = assertNotNull(assertIs<WorkStep.Completed<FloatLpResult?>>(step).value)

                    assertTrue(pauses > 0)
                    assertTrue(sliced.lastNumericalMetrics.dualPerturbations >= 1)
                    assertEquals(expected.objective, result.objective)
                    assertEquals(expected.primal.toList(), result.primal.toList())
                    assertEquals(uninterrupted.lastMetrics.pivots, sliced.lastMetrics.pivots)
                    assertEquals(uninterrupted.lastMetrics.workOps, sliced.lastMetrics.workOps)
                    assertEquals(
                        uninterrupted.lastNumericalMetrics.dualPerturbations,
                        sliced.lastNumericalMetrics.dualPerturbations,
                    )
                    assertEquals(uninterrupted.lastTermination, sliced.lastTermination)
                }
            }
        }
    }

    @Test
    fun `stopping during dual cost perturbation should withhold the truncated bound`() {
        val lp = degenerateSetPartitioning()
        val fullPivots = RevisedSimplex(lp).use { solver ->
            assertNotNull(solver.solve())
            assertTrue(solver.lastNumericalMetrics.dualPerturbations >= 1)
            solver.lastPivots
        }
        RevisedSimplex(lp, iterationLimit = fullPivots - 1).use { solver ->
            val result = solver.solve()

            assertNull(result)
            assertEquals(LpFloatTermination.PIVOTS, solver.lastTermination)
            assertTrue(solver.lastNumericalMetrics.dualPerturbations >= 1)
            assertNull(solver.solvedExactState)
        }
    }

    @Test
    fun `dual stall recovery should certify infeasibility on an infeasible degenerate lp`() {
        val lp = degenerateSetPartitioning(rows = 48, cols = 220, maxTotalSelected = 11L)
        RevisedSimplex(lp, iterationLimit = 400).use { solver ->
            val result = solver.solve()
            val certified = certifyLpResult(lp, solver, result)

            assertNull(result)
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, solver.lastTermination)
            assertTrue(solver.lastNumericalMetrics.dualPerturbations >= 1)
            assertNotNull(solver.infeasibleRay)
            assertEquals(LpVerdict.INFEASIBLE, certified.verdict)
        }
    }

    @Test
    fun `dual stall threshold cap should perturb earlier on larger degenerate bases without losing optimality`() {
        val lp = degenerateSetPartitioning(rows = 60, cols = 200, width = 4, seed = 1L)
        val uncapped = LpEngineTuning.DEFAULT.copy(dualStallMaxThreshold = 2 * lp.m)

        val cappedPivots: Int
        val cappedBound: BigFraction?
        RevisedSimplex(lp, tuning = LpEngineTuning.DEFAULT).use { solver ->
            val result = assertNotNull(solver.solve())
            val certified = verifyExactBasis(lp, result.basis)
            assertTrue(certified.complementary)
            assertTrue(solver.lastNumericalMetrics.dualPerturbations >= 1)
            cappedPivots = solver.lastPivots
            cappedBound = certified.bound?.value
        }

        val uncappedPivots: Int
        val uncappedBound: BigFraction?
        RevisedSimplex(lp, tuning = uncapped).use { solver ->
            val result = assertNotNull(solver.solve())
            val certified = verifyExactBasis(lp, result.basis)
            assertTrue(certified.complementary)
            assertTrue(solver.lastNumericalMetrics.dualPerturbations >= 1)
            uncappedPivots = solver.lastPivots
            uncappedBound = certified.bound?.value
        }

        assertEquals(uncappedBound, cappedBound)
        assertTrue(
            cappedPivots < uncappedPivots,
            "capped stall threshold ($cappedPivots pivots) should beat uncapped ($uncappedPivots pivots)",
        )
    }

    @Test
    fun `dual ratio ordering should prioritize a slightly dual infeasible column over a positive ratio column`() {
        val lp = singleRealRowLp(doubleArrayOf(1e-6, 1.0), Relation.GE, 1.0) {
            addRealVar(0.0, 2_000_000.0, cost = -8e-8)
            addRealVar(0.0, 10.0, cost = 0.05)
        }
        val warm = Basis(intArrayOf(2), arrayOf(VarStatus.AT_LOWER, VarStatus.AT_LOWER, VarStatus.BASIC))

        RevisedSimplex(lp, iterationLimit = 2, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = assertNotNull(solver.solve(warm))

            assertTrue(result.optimal)
            assertTrue(abs(result.objective - (-0.08)) <= 1e-6)
        }
    }

    @Test
    fun `dual ratio ordering should keep tiny negative noise within Harris tolerance behind a clean unit pivot`() {
        val lp = singleRealRowLp(doubleArrayOf(1e-6, 1.0), Relation.GE, 1.0) {
            addRealVar(0.0, 2_000_000.0, cost = -1e-9)
            addRealVar(0.0, 10.0, cost = 0.0)
        }
        val warm = Basis(intArrayOf(2), arrayOf(VarStatus.AT_LOWER, VarStatus.AT_LOWER, VarStatus.BASIC))

        RevisedSimplex(lp, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = assertNotNull(solver.solve(warm))

            assertEquals(1, result.basis.basicVars[0])
            assertTrue(abs(result.objective) <= 1e-7)
        }
    }
}
