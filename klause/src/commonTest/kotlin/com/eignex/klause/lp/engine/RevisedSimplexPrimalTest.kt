package com.eignex.klause.lp.engine

import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.simplex.basis.BasisSolveQuality
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RevisedSimplexPrimalTest {

    @Test
    fun `primal stops should report their invocation caps`() {
        val model = separateRows(2, 1L, Relation.GE, 1L) { addVar(0L, 3L, cost = 1L) }
        for ((work, pivots, expected) in listOf(
            Triple(1L, 100, LpFloatTermination.WORK),
            Triple(0L, 1, LpFloatTermination.PIVOTS),
        )) {
            RevisedSimplex(model, workLimit = work, iterationLimit = pivots).use { solver ->
                assertNull(solver.solvePrimal())

                assertEquals(expected, solver.lastTermination)
            }
        }
    }

    @Test
    fun `native lower upper free and fixed seats should certify their source optimum`() {
        val model = exactModel(
            listOf(exactColumn(2L), exactColumn(upper = -1L), exactColumn(), exactColumn(3L, 3L), exactColumn()),
            matrix = List(4) { exactEntries(1L) },
            rhs = longArrayOf(10L),
            costs = longArrayOf(1L, -1L, 0L, 7L, 0L),
        )

        val certified = solveAndCertify(model)

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
        assertEquals(listOf(2L, -1L, 0L, 3L).map(BigFraction::ofLong), certified.exactPrimal)
        assertEquals(BigFraction.ofLong(24L), certified.lowerBound)
        val statuses = assertNotNull(certified.float).basis.status
        assertEquals(VarStatus.AT_LOWER, statuses[0])
        assertEquals(VarStatus.AT_UPPER, statuses[1])
        assertEquals(VarStatus.FREE, statuses[2])
        assertEquals(VarStatus.FIXED, statuses[3])
        val support = assertNotNull(assertNotNull(certified.bound).support)
        assertEquals(setOf(-1L, -4L, -7L), support.sides.map { it.witness }.toSet())
    }

    @Test
    fun `nonzero logical cost should repair a feasible but dual infeasible initial basis`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val box = ExactLpBounds(ExactLpSide(zero), ExactLpSide(one))
        val model = exactModel(
            listOf(ExactLpColumn(box), ExactLpColumn(box)),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(1L),
            costs = longArrayOf(0L, 1L),
        )

        val certified = solveAndCertify(model)

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
        assertEquals(listOf(BigFraction.ONE), certified.exactPrimal)
        assertEquals(BigFraction.ZERO, certified.lowerBound)
    }

    @Test
    fun `distinct exact endpoints sharing a double should not export a fixed status`() {
        val lower = ExactLpNumber.of(9007199254740992L)
        val upper = ExactLpNumber.of(9007199254740993L)
        val model = exactModel(
            listOf(exactColumn(9007199254740992L, 9007199254740993L), exactColumn()),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(9007199254740992L),
            costs = longArrayOf(1L, 0L),
        )

        val certified = solveAndCertify(model)

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
        assertEquals(listOf(lower.value), certified.exactPrimal)
        assertEquals(lower.value, certified.lowerBound)
        assertEquals(VarStatus.AT_LOWER, assertNotNull(certified.float).basis.status[0])
        assertFalse(model.column(0).bounds.fixed)
        assertEquals(lower.value.toDouble(), upper.value.toDouble())
    }

    @Test
    fun `the bound-flipping ratio test should flip entering variables to their upper bound`() {
        // The loose row never blocks, so both pivots are bound flips.
        val model = singleRowLp(longArrayOf(1L, 1L), Relation.LE, 5L) {
            addVar(0L, 1L, cost = -1L)
            addVar(0L, 1L, cost = -1L)
        }
        val result = RevisedSimplex(model).solvePrimal()
        assertTrue(result != null)
        assertEquals(-2.0, result.objective, 1e-9)
    }

    @Test
    fun `quality restarts should continue past four recoveries until solved or work is exhausted`() {
        val model = separateRows(40, 1L, Relation.LE, 0L) { addVar(0L, 1L, cost = -1L) }
        RevisedSimplex(
            model,
            basisSolverFactory = { matrix -> PersistentlyBadQualitySolver(KotlinBasisSolver(matrix)) },
        ).use { solver ->
            val result = assertNotNull(solver.solvePrimal())

            assertTrue(result.optimal)
            assertTrue(solver.lastRefactorPolicyMetrics.residualTriggers > 4L)
            assertTrue(solver.lastMetrics.numericalRecoveryRefactorizations > 4)
        }
        RevisedSimplex(
            model,
            workLimit = 1_000L,
            basisSolverFactory = { matrix -> PersistentlyBadQualitySolver(KotlinBasisSolver(matrix)) },
        ).use { solver ->
            assertNull(solver.solvePrimal())
            assertEquals(LpFloatTermination.WORK, solver.lastTermination)
        }
        RevisedSimplex(
            model,
            basisSolverFactory = { matrix -> PersistentlyBadQualitySolver(KotlinBasisSolver(matrix)) },
        ).use { solver ->
            val limited = solver.withFloatAllowance(LpFloatAllowance(work = 0L, iterations = 0, restarts = 2)) {
                solver.solvePrimal()
            }
            assertNull(limited)
            assertEquals(LpFloatTermination.NUMERICAL, solver.lastTermination)
        }
    }

    @Test
    fun `phase two should carry basic values and duals across pivots and bound flips`() {
        val builder = LpBuilder()
        val flipped = builder.addVar(0L, 1L, cost = -20L)
        val vars = IntArray(6) { builder.addVar(0L, 10L, cost = -(it + 1).toLong()) }
        builder.addRow(intArrayOf(flipped), longArrayOf(1L), Relation.LE, 5L)
        for (i in vars.indices) {
            if (i == 0) {
                builder.addRow(intArrayOf(vars[0]), longArrayOf(1L), Relation.LE, 2L)
            } else {
                builder.addRow(intArrayOf(vars[i - 1], vars[i]), longArrayOf(-1L, 1L), Relation.LE, 2L)
            }
        }
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
        ).use { solver ->
            solver.enableProgressTrace()
            val result = assertNotNull(solver.solvePrimal())
            val checked = verifyExactBasis(model, result.basis)
            val trace = assertNotNull(solver.progressTrace)

            assertTrue(result.pivots >= 5, "expected at least 5 pivots, got ${result.pivots}")
            assertEquals(2, trace.basisSolves[SimplexBasisOperation.DENSE_FTRAN])
            val transposeSolves = solver.lastMetrics.objectiveTransposeSolves
            assertTrue(
                transposeSolves < result.pivots.toLong(),
                "expected carried duals across ${result.pivots} pivots, got $transposeSolves",
            )
            assertTrue(trace.primalValueUpdates >= result.pivots)
            assertEquals(VarStatus.AT_UPPER, result.basis.status[flipped])
            assertTrue(checked.complementary)
            assertEquals(assertNotNull(checked.bound).value.toDouble(), result.objective, 1e-9)
        }
    }

    @Test
    fun `phase two should refresh carried state before reporting unboundedness`() {
        val builder = LpBuilder()
        val bounded = builder.addVar(0L, 5L, cost = -10L)
        val open = builder.addRealVar(0.0, Double.POSITIVE_INFINITY, cost = -1.0)
        builder.addRow(intArrayOf(bounded), longArrayOf(1L), Relation.LE, 2L)
        builder.addRow(intArrayOf(bounded, open), longArrayOf(1L, -1L), Relation.LE, 5L)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            assertNull(solver.solvePrimal())

            assertEquals(LpFloatTermination.UNBOUNDED_CANDIDATE, solver.lastTermination)
            assertTrue(solver.lastPivots >= 1)
            val recession = assertNotNull(solver.floatRecession)
            assertTrue(recession.direction[open] > 0.0)
        }
    }

    @Test
    fun `primal Harris ratio test should prefer the larger pivot on degenerate ties`() {
        val builder = LpBuilder()
        val x = builder.addRealVar(0.0, 10.0, cost = -5.0)
        val y = builder.addRealVar(0.0, 10.0, cost = -1.0)
        // Both rows block x at t = 0: row 0 has a tiny pivot 1e-5, row 1 has a unit pivot 1.0.
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1e-5), Relation.LE, 0.0)
        builder.addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.LE, 0.0)
        builder.addRealRow(intArrayOf(x, y), doubleArrayOf(1.0, 1.0), Relation.LE, 3.0)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(
            model,
            scalingOptions = LpScalingOptions(enabled = false),
            tuning = LpEngineTuning.DEFAULT.copy(primalDevexMinRows = 2),
        ).use { solver ->
            val result = assertNotNull(solver.solvePrimal())

            assertTrue(result.optimal)
            assertEquals(-3.0, result.objective, 1e-9)
            assertEquals(0.0, result.primal[x], 1e-7)
            assertEquals(3.0, result.primal[y], 1e-7)
            // Harris selects row 1 (pivot 1.0) over row 0 (pivot 1e-5) when x enters on the degenerate tie.
            assertEquals(x, result.basis.basicVars[1])
        }
    }

    @Test
    fun `primal Devex pricing should reach certified optimum on multi-row models`() {
        val builder = LpBuilder()
        val vars = IntArray(10) { i -> builder.addRealVar(0.0, 10.0, cost = -(i + 1).toDouble()) }
        for (i in vars.indices) {
            val next = vars[(i + 1) % vars.size]
            builder.addRealRow(intArrayOf(vars[i], next), doubleArrayOf(1.0, 2.0), Relation.LE, 9.0)
        }
        val model = builder.build(Sense.MINIMIZE)

        val expectedObjective = RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { dual ->
            assertNotNull(dual.solve()).objective
        }
        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = assertNotNull(solver.solvePrimal())
            val checked = verifyExactBasis(model, result.basis)

            assertTrue(result.optimal)
            assertTrue(checked.complementary)
            assertTrue(result.pivots > 0)
            assertEquals(expectedObjective, result.objective, 1e-7)
        }
    }

    @Test
    fun `unscaled primal phase should flip a Double MAX_VALUE upper bound instead of returning unbounded`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, Double.MAX_VALUE, cost = -1.0)
            addRealRow(intArrayOf(x), doubleArrayOf(-1.0), Relation.LE, 0.0)
        }.build(Sense.MINIMIZE)

        for (devexMinRows in listOf(LpEngineTuning.DEFAULT.primalDevexMinRows, 1)) {
            RevisedSimplex(
                model,
                scalingOptions = LpScalingOptions(enabled = false),
                tuning = LpEngineTuning.DEFAULT.copy(primalDevexMinRows = devexMinRows),
            ).use { solver ->
                val result = assertNotNull(solver.solvePrimal())

                assertTrue(result.optimal)
                assertEquals(VarStatus.AT_UPPER, result.basis.status[0])
                assertEquals(Double.MAX_VALUE, result.primal[0])
                assertEquals(-Double.MAX_VALUE, result.objective)
            }
        }
    }
}

private class PersistentlyBadQualitySolver(private val delegate: BasisSolver) : BasisSolver by delegate {
    override fun solveQuality(rhs: DoubleArray, solution: IndexedVector, transpose: Boolean): BasisSolveQuality =
        BasisSolveQuality(1e-4, 1e-4)
}
