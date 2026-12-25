package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.propagation.bake
import kotlin.test.Test
import kotlin.test.assertTrue

class AffinePivotQueueTest {
    @Test
    fun `definitions that fill the matrix least should fold first into a row that absorbs a limited number`() {
        val totals = 20
        val costly = 10
        val domains = Array(3 * totals + costly) { IntDomain(0, 4) }
        val sum = Linear(LongArray(totals) { 1L }, IntArray(totals) { it }, LinearOp.LE, totals.toLong())
        val definitions = List(totals) {
            val part = totals + 2 * it
            Linear(longArrayOf(1L, -1L, -1L), intArrayOf(it, part, part + 1), LinearOp.EQ, 0L)
        }
        // A second reader raises the fill of the definitions with the lowest ids.
        val readers = List(costly) { Linear(longArrayOf(1L, 1L), intArrayOf(it, 3 * totals + it), LinearOp.LE, 6L) }
        val source = Problem(0, domains.size, domains, listOf(sum) + definitions + readers)

        val reduced = Presolver.run(source.bake(), PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1))

        assertTrue(reduced.problem.factors.none { factor -> factor.intVars.any { it in costly until totals } })
    }
}
