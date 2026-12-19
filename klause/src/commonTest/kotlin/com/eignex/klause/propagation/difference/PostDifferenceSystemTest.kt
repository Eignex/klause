package com.eignex.klause.propagation.difference

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PostDifferenceSystemTest {

    private fun problemOf(vararg factors: Factor) = Problem(
        numBoolVars = 4,
        numIntVars = 3,
        intDomains = Array(3) { IntDomain(0, 10) },
        factors = arrayOf(*factors),
    ).bake()

    private fun reified(aux: Int, hi: Int, lo: Int, bound: Long) =
        Linear.reified(Lit.make(aux, true), longArrayOf(1, -1), intArrayOf(hi, lo), LinearOp.LE, bound)

    @Test
    fun `reified difference rows should gain one system factor and keep the rows it reads`() {
        val problem = problemOf(reified(0, 1, 0, -1L), reified(1, 2, 1, -1L))
        val posted = problem.withDifferenceSystem()
        assertEquals(problem.factors.size + 1, posted.factors.size)
        assertTrue(posted.factors.last() is DifferenceSystem)
        assertEquals(2, posted.factors.count { it is Linear && it.isEquivalent })
    }

    @Test
    fun `unary guarded bounds should retain their original propagators without a joint system`() {
        val problem = Problem(
            1,
            1,
            arrayOf(IntDomain(0, 10)),
            arrayOf(Linear.reified(Lit.make(0, true), longArrayOf(1), intArrayOf(0), LinearOp.LE, 5L)),
        ).bake()

        assertSame(problem, problem.withDifferenceSystem())
    }

    @Test
    fun `declared fixed endpoints should leave guarded rows with their original propagators`() {
        for (fixed in listOf(0L, 1L, 5L)) {
            val problem = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 10), IntDomain(fixed, fixed)),
                arrayOf(reified(0, 0, 1, 0L)),
            ).bake()

            assertSame(problem, problem.withDifferenceSystem())
        }
    }

    @Test
    fun `root-propagated fixed endpoints should leave guarded rows with their original propagators`() {
        val problem = problemOf(
            reified(0, 1, 0, 0L),
            Linear(longArrayOf(1), intArrayOf(0), LinearOp.EQ, 1L),
        )

        assertTrue(problem.rootIntDomain(0).isFixed)
        assertSame(problem, problem.withDifferenceSystem())
    }

    @Test
    fun `unconditional differences between unfixed columns should retain a graph for unary guards`() {
        val problem = problemOf(
            reified(0, 0, 2, 5L),
            Linear(longArrayOf(1, -1), intArrayOf(1, 0), LinearOp.LE, -1L),
            Linear(longArrayOf(1), intArrayOf(2), LinearOp.EQ, 0L),
        )

        assertTrue(problem.withDifferenceSystem().factors.last() is DifferenceSystem)
    }

    @Test
    fun `a model with over-heavy declared ranges should keep its guarded difference system`() {
        val clamp = 1L shl 62
        val problem = Problem(
            numBoolVars = 4,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(-clamp, clamp) },
            factors = arrayOf<Factor>(reified(0, 1, 0, -1L), reified(1, 2, 1, -1L)),
        ).bake()
        assertTrue(problem.withDifferenceSystem().factors.last() is DifferenceSystem)
    }
}
