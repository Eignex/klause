package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertNotNull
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
        val product = Product(0, 1, 2)
        val fix = Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 2)
        val source = Problem(
            0, 3, arrayOf(IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 16)), listOf(product, fix),
        )
        val config = PresolveConfig.parse("off,+structural")
        val prepared = PresolvePipeline.prepareSource(source, config, finiteLane = true)
        assertNotNull(prepared.structuralCoverage)

        val result = PresolvePipeline.run(prepared, null, config, solutionSetSensitive = false)

        assertTrue(PresolvePass.REDUCE_STRUCTURAL.id in result.stats.passes)
        assertTrue(result.problem.factors.none { it === product })
    }
}
