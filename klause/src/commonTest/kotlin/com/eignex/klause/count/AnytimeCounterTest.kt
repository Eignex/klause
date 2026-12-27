package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class AnytimeCounterTest {

    @Test
    fun `repeated projection coordinates should not multiply distinct counts`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 1)), emptyArray()).bake()
        val configurations = listOf(
            ExactCountConfig(samplingSet = intArrayOf(0, 0)) to 2L,
            ExactCountConfig(intSamplingSet = intArrayOf(0, 0)) to 2L,
            ExactCountConfig(samplingSet = intArrayOf(0, 0), intSamplingSet = intArrayOf(0, 0)) to 4L,
        )

        for ((config, expected) in configurations) {
            val count = AnytimeCounter.run(problem, config).last()

            assertTrue(count.exact)
            assertEquals(expected, count.estimate)
        }
    }

    private fun assertCountsOnePerCheck(problem: Problem, total: Long) {
        val solver = BacktrackSolver(problem.bake())
        for (budget in 1L..total + 1L) {
            val result = solver.exactCount(ExactCountConfig(maxChecks = budget)).last()

            assertEquals(budget - 1L, result.lower, "budget=$budget")
            assertEquals(total, result.upper, "budget=$budget")
            assertEquals(budget == total + 1L, result.exact, "budget=$budget")
        }
    }

    @Test
    fun `Boolean counting should retain an unchecked sibling when the budget ends`() {
        assertCountsOnePerCheck(boolProblem(1), total = 2L)
    }

    @Test
    fun `integer counting should retain unchecked values across holes`() {
        val domain = IntDomain(-3, 3).excludeValues(longArrayOf(-2, -1, 1, 2))!!

        assertCountsOnePerCheck(intColumns(domain), total = 3L)
    }

    @Test
    fun `sparse integer values across a wide span should have their exact projected mass`() {
        val clamp = 1L shl 53
        val domain = intDomainFromSurvivors(longArrayOf(-clamp, 0L, clamp))

        assertCountsOnePerCheck(intColumns(domain), total = 3L)
    }

    @Test
    fun `bounded check budget should count a prefix of an unindexable integer domain`() {
        val domain = IntDomain(0L, Int.MAX_VALUE.toLong())
        val solver = BacktrackSolver(Problem(0, 1, arrayOf(domain), emptyArray()).bake())

        val result = solver.exactCount(ExactCountConfig(maxChecks = 3L)).last()

        assertEquals(2L, result.lower)
        assertEquals(Int.MAX_VALUE.toLong() + 1L, result.upper)
        assertFalse(result.exact)
    }

    @Test
    fun `integer counting should stop at the largest Long value without wrapping`() {
        val domain = IntDomain(Long.MAX_VALUE - 1L, Long.MAX_VALUE)
        val solver = BacktrackSolver(Problem(0, 1, arrayOf(domain), emptyArray()).bake())

        val result = solver.exactCount(ExactCountConfig(maxChecks = 3L)).last()

        assertEquals(
            Count(2L, 2L, 2L, exact = true, confidence = 1.0, semantics = solver.problem.semantics), result,
        )
    }

    @Test
    fun `mixed projection should retain the deeper frontier at every budget boundary`() {
        val solver = BacktrackSolver(Problem(2, 2, Array(2) { IntDomain(0, 2) }, emptyArray()).bake())
        val config = ExactCountConfig(samplingSet = intArrayOf(1), intSamplingSet = intArrayOf(0), reportEvery = 1L)

        val expectedLower = listOf(0L, 0L, 1L, 2L, 3L, 3L, 4L, 5L, 6L)
        for (budget in 1L..9L) {
            val reports = solver.exactCount(config.copy(maxChecks = budget)).toList()

            for (report in reports) {
                assertTrue(report.lower <= 6L && report.upper >= 6L, "budget=$budget: $report")
                assertEquals(1.0, report.confidence)
                assertTrue(report.estimate in report.lower..report.upper)
            }
            for ((previous, next) in reports.zipWithNext()) {
                assertTrue(next.lower >= previous.lower)
                assertTrue(next.upper <= previous.upper)
            }
            assertEquals(expectedLower[budget.toInt() - 1], reports.last().lower, "budget=$budget")
            assertEquals(budget == 9L, reports.last().exact, "budget=$budget")
        }
    }

    @Test
    fun `infeasible children should tighten the upper bound without discarding feasible siblings`() {
        val problem = boolProblem(2, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))
        val solver = BacktrackSolver(problem.bake())
        val lowerBounds = listOf(0L, 0L, 0L, 1L, 1L, 2L, 3L)
        val upperBounds = listOf(4L, 4L, 3L, 3L, 3L, 3L, 3L)

        for (budget in 1L..7L) {
            val reports = solver.exactCount(ExactCountConfig(maxChecks = budget, reportEvery = 1L)).toList()
            val result = reports.last()

            assertEquals(lowerBounds[budget.toInt() - 1], result.lower, "budget=$budget")
            assertEquals(upperBounds[budget.toInt() - 1], result.upper, "budget=$budget")
            assertEquals(budget == 7L, result.exact, "budget=$budget")
            for ((previous, next) in reports.zipWithNext()) {
                assertTrue(next.lower >= previous.lower)
                assertTrue(next.upper <= previous.upper)
            }
        }
    }

    @Test
    fun `undecided feasibility should retain the whole projected space`() {
        val readers = listOf(
            Cardinality(IntArray(3) { Lit.make(it, true) }, min = 0, max = 3),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
        )
        val solver = BacktrackSolver(Problem(3, 1, arrayOf(IntDomain(0, 2)), readers).bake())
        val projections = listOf(
            ExactCountConfig(samplingSet = intArrayOf(0)),
            ExactCountConfig(intSamplingSet = intArrayOf(0)),
            ExactCountConfig(samplingSet = intArrayOf(0), intSamplingSet = intArrayOf(0)),
            ExactCountConfig(samplingSet = intArrayOf()),
        )

        for ((config, upper) in projections.zip(listOf(2L, 3L, 6L, 1L))) {
            val result = solver.exactCount(config.copy(maxDecisionsPerCheck = 0L)).last()

            assertEquals(0L, result.lower)
            assertEquals(upper, result.upper)
            assertFalse(result.exact)
        }
    }

    @Test
    fun `empty and fixed projections should count one after feasibility is proven`() {
        val solver = BacktrackSolver(Problem(1, 1, arrayOf(IntDomain(4, 4)), emptyArray()).bake())
        val configs = listOf(
            ExactCountConfig(samplingSet = intArrayOf(), maxChecks = 1L),
            ExactCountConfig(intSamplingSet = intArrayOf(0), maxChecks = 2L),
        )

        for (config in configs) {
            val result = solver.exactCount(config).last()

            assertEquals(
                Count(1L, 1L, 1L, exact = true, confidence = 1.0, semantics = solver.problem.semantics), result,
            )
        }
    }

    @Test
    fun `model without variables should have one empty projection`() {
        val solver = BacktrackSolver(Problem(0, 0, emptyArray(), emptyArray()).bake())

        val result = solver.exactCount(ExactCountConfig(maxChecks = 1L)).last()

        assertEquals(
            Count(1L, 1L, 1L, exact = true, confidence = 1.0, semantics = solver.problem.semantics), result,
        )
    }

    @Test
    fun `infeasible roots should count zero for empty and nonempty projections`() {
        val problem = boolProblem(1, Clause(intArrayOf(Lit.make(0, true))), Clause(intArrayOf(Lit.make(0, false))))
        val solver = BacktrackSolver(problem.bake())

        for (projection in listOf(null, intArrayOf())) {
            val result = solver.exactCount(ExactCountConfig(samplingSet = projection, maxChecks = 1L)).last()

            assertEquals(
                Count(0L, 0L, 0L, exact = true, confidence = 1.0, semantics = solver.problem.semantics), result,
            )
        }
    }

    @Test
    fun `integer subtree products beyond Double precision should be exact`() {
        val solver = BacktrackSolver(Problem(0, 34, Array(34) { IntDomain(0, 2) }, emptyArray()).bake())

        val result = solver.exactCount(ExactCountConfig(maxChecks = 1L, maxDecisionsPerCheck = 0L)).last()

        assertEquals(0L, result.lower)
        assertEquals(16_677_181_699_666_569L, result.upper)
        assertFalse(result.exact)
    }

    @Test
    fun `overflowing frontier should retain an unbounded upper after a child is checked`() {
        val problem = Problem(
            1024,
            0,
            emptyArray(),
            Array(1024) { Clause(intArrayOf(Lit.make(it, true))) },
        )
        val solver = BacktrackSolver(problem.bake())

        val reports = solver.exactCount(ExactCountConfig(maxChecks = 2L, reportEvery = 1L)).toList()

        for (report in reports) {
            assertEquals(0L, report.lower)
            assertEquals(Long.MAX_VALUE, report.upper)
            assertFalse(report.exact)
        }
    }

    @Test
    fun `caller cancellation should stop exact counting with sound interval bounds`() {
        val solver = BacktrackSolver(boolProblem(4).bake())
        var polls = 0

        val reports = solver.exactCount(
            ExactCountConfig(reportEvery = 1L, cancellation = ExecutionControl { ++polls > 5 }),
        ).toList()
        val last = reports.last()

        assertFalse(last.exact)
        assertEquals(1.0, last.confidence)
        assertTrue(last.lower <= 16L && last.upper >= 16L)
        assertTrue(last.lower < last.upper)
        for ((previous, next) in reports.zipWithNext()) {
            assertTrue(next.lower >= previous.lower)
            assertTrue(next.upper <= previous.upper)
        }
    }

    @Test
    fun `exact counting over a large free Boolean projection should avoid quadratic suffix storage`() {
        val solver = BacktrackSolver(boolProblem(100_000).bake())

        val cancelled = solver.exactCount(
            ExactCountConfig(maxChecks = 1L, cancellation = ExecutionControl { true }),
        ).last()
        val singleCheck = solver.exactCount(ExactCountConfig(maxChecks = 1L)).last()

        for (result in listOf(cancelled, singleCheck)) {
            assertEquals(0L, result.lower)
            assertEquals(Long.MAX_VALUE, result.upper)
            assertFalse(result.exact)
        }
    }

    @Test
    fun `exact counting should descend into a child and report before expanding wide siblings`() {
        val solver = BacktrackSolver(intColumns(IntDomain(1L, 1_000_000L), IntDomain(0L, 1L)).bake())

        val reports = solver.exactCount(ExactCountConfig(maxChecks = 4L, reportEvery = 1L)).toList()

        assertTrue(reports.size >= 4, "expected per-check reports, got ${reports.size}")
        assertTrue(reports.any { it.lower == 1L }, "expected intermediate leaf report: $reports")
        assertEquals(2L, reports.last().lower)
        assertEquals(2_000_000L, reports.last().upper)
        assertFalse(reports.last().exact)
    }
}
