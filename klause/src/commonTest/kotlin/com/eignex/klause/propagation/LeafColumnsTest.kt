package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LeafColumnsTest {
    @Test
    fun `unread columns should be the ones no factor declares`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            numBoolVars = 3,
        )

        val unread = assertNotNull(unreadColumnsOf(problem))

        assertEquals(listOf(false, false, true), (0 until 3).map(unread::bool))
        assertEquals(listOf(true, true), (0 until 2).map(unread::int))
    }

    @Test
    fun `a model whose every column has a reader should have no unread columns`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3)),
            Clause(intArrayOf(Lit.make(0, true))),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
            numBoolVars = 1,
        )

        assertNull(unreadColumnsOf(problem))
    }

    @Test
    fun `objective terms should keep their columns decided`() {
        val problem = intProblem(arrayOf(IntDomain(0, 3)), numBoolVars = 2)
        val unread = assertNotNull(unreadColumnsOf(problem))

        val kept = assertNotNull(unread.withoutTerms(longArrayOf(0L, 3L), longArrayOf(0L)))

        assertEquals(listOf(true, false), (0 until 2).map(kept::bool))
        assertEquals(true, kept.int(0))
    }
}
