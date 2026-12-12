package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SourceStructuralCoverageTest {
    @Test
    fun `finite input should revisit a reader when its domain gains an interior hole`() {
        val contiguous = IntDomain(0, 4)
        val left = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4)
        val right = Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 4)
        val factors = listOf(left, right)
        val source = Problem(0, 2, arrayOf(contiguous, contiguous), factors)
        val finite = Problem(
            0, 2, arrayOf(contiguous.excludeValue(2), contiguous), factors, settings = source.settings,
        ).bake()

        val selection = SourceStructuralCoverage(source, false).select(finite, false, ExecutionControl.Never)

        assertContentEquals(intArrayOf(0), assertNotNull(selection).denseRows)
    }

    @Test
    fun `finite input should revisit an extra occurrence of a retained factor`() {
        val domain = IntDomain(0, 4)
        val first = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4)
        val keep = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0)
        val source = Problem(0, 1, arrayOf(domain), listOf(first, keep))
        val finite = Problem(0, 1, arrayOf(domain), listOf(first, keep, first), settings = source.settings).bake()

        val selection = SourceStructuralCoverage(source, false).select(finite, false, ExecutionControl.Never)

        assertContentEquals(intArrayOf(2), assertNotNull(selection).denseRows)
    }

    @Test
    fun `root propagation should expose a structural rewrite after a source miss`() {
        var retainedVisits = 0
        val product = Product(0, 1, 2)
        val fix = Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 2)
        val independent = Linear(intArrayOf(1), intArrayOf(3), LinearOp.LE, 4)
        val retained = object : Factor by independent, Propagator by independent.propagatorProjection() {
            override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
                retainedVisits++
                return FactorReduction.Unchanged
            }
        }
        val source = Problem(
            1, 4, arrayOf(IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 16), IntDomain(0, 4)),
            listOf(product, fix, retained),
        )
        for (setting in listOf("off,+structural", "off,+structural,+bce")) {
            retainedVisits = 0
            val config = PresolveConfig.parse(setting).withEffort(maxRounds = 1)
            val prepared = PresolvePipeline.prepareSource(source, config, finiteLane = true)
            assertNotNull(prepared.structuralCoverage)

            val result = PresolvePipeline.run(prepared, null, config, solutionSetSensitive = false)

            assertTrue(PresolvePass.REDUCE_STRUCTURAL.id in result.stats.passes)
            assertTrue(result.problem.factors.none { it === product })
            assertEquals(1, retainedVisits)
        }
    }

    @Test
    fun `a mostly removed source should fall back within the finite slice`() {
        val domains = Array(3) { IntDomain(2, 4) }.also { it[0] = IntDomain(2, 2) }
        domains[2] = IntDomain(4, 8)
        val removed = Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 4)
        val source = Problem(0, 3, domains, List(64) { removed })
        val finite = Problem(0, 3, domains, listOf(Product(0, 1, 2)), settings = source.settings).bake()
        val budget = PresolveBudget(150L)
        val token = budget.slice(150L)

        val selection = SourceStructuralCoverage(source, false).select(finite, false, token)

        assertNull(assertNotNull(selection).denseRows)
        assertTrue(budget.spent() < 5L)
        assertTrue(PresolvePass.REDUCE_STRUCTURAL.applyFinite(finite, PresolveContext.EMPTY.withCancellation(token))
            .droppedIndices.contentEquals(intArrayOf(0)))
    }

    @Test
    fun `a stopped source structural scan should publish no coverage`() {
        var visits = 0
        var stopped = false
        val linear = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4)
        val row = object : Factor by linear {
            override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
                visits++
                return FactorReduction.Unchanged
            }
        }
        val source = Problem(0, 1, arrayOf(IntDomain(0, 4)), listOf(row, row))
        val token = object : ExecutionControl() {
            override val stopPolling = StopPolling(1)
            override fun isCancelled(): Boolean = if (visits == 0 || stopped) false else true.also { stopped = true }
        }

        val prepared = PresolvePipeline.prepareSource(
            source, PresolveConfig.parse("off,+structural"), cancellation = token, finiteLane = true,
        )

        assertTrue(stopped)
        assertEquals(1, visits)
        assertNull(prepared.structuralCoverage)
    }
}
