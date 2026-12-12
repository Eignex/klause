package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ChangedPresolveRowsTest {
    @Test
    fun `interior exclusions should wake only the rows reading the changed column`() {
        val domain = IntDomain(0, 4)
        val session = PresolveSession(
            Problem(
                0, 2, arrayOf(domain, domain),
                listOf(
                    Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
                    Linear(longArrayOf(1), intArrayOf(1), LinearOp.LE, 4),
                ),
            ).bake(),
        )
        val rows = ChangedPresolveRows(session)
        val pass = PresolvePass.REDUCE_DIOPHANTINE
        val token = ExecutionControl.Never
        rows.complete(pass, assertNotNull(rows.select(pass, token)))

        assertTrue(session.apply(PresolveDelta(domains = arrayOf(domain.excludeValue(2), domain))))

        assertContentEquals(intArrayOf(0), assertNotNull(rows.select(pass, token)).denseRows)
    }

    @Test
    fun `a new row should use its dense position after an earlier factor drops`() {
        val first = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val keep = Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true)))
        val add = Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 4)
        val session = PresolveSession(Problem(2, 1, arrayOf(IntDomain(0, 4)), listOf(first, keep)).bake())
        val rows = ChangedPresolveRows(session)
        val pass = PresolvePass.STRENGTHEN_COEFFICIENTS
        val token = ExecutionControl.Never
        rows.complete(pass, assertNotNull(rows.select(pass, token)))
        session.passInput()

        assertTrue(session.applyDelta(PassDelta(droppedIndices = intArrayOf(0), addedFactors = listOf(add))))

        assertContentEquals(intArrayOf(1), assertNotNull(rows.select(pass, token)).denseRows)
    }

    @Test
    fun `a new assertion should reconsider guarded Diophantine rows`() {
        val optional = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val guarded = ReifiedLinear(0, intArrayOf(6, 10), intArrayOf(0, 1), LinearOp.EQ, 30)
        val session = PresolveSession(
            Problem(2, 2, arrayOf(IntDomain(0, 5), IntDomain(0, 3)), listOf(optional, guarded)).bake(),
        )
        val rows = ChangedPresolveRows(session)
        val pass = PresolvePass.REDUCE_DIOPHANTINE
        val token = ExecutionControl.Never
        rows.complete(pass, assertNotNull(rows.select(pass, token)))
        session.passInput()

        val asserted = Clause(intArrayOf(Lit.make(0, true)))
        assertTrue(session.applyDelta(PassDelta(addedFactors = listOf(asserted))))

        assertNull(assertNotNull(rows.select(pass, token)).denseRows)
    }

    @Test
    fun `a root rebuild should discard the remembered rows`() {
        val first = Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 4)
        val initial = Problem(0, 1, arrayOf(IntDomain(0, 3)), listOf(first)).bake()
        val session = PresolveSession(initial)
        val rows = ChangedPresolveRows(session)
        val pass = PresolvePass.REDUCE_STRUCTURAL
        val token = ExecutionControl.Never
        rows.complete(pass, assertNotNull(rows.select(pass, token)))
        session.passInput()

        assertTrue(session.applyDelta(PassDelta(domains = arrayOf(IntDomain(0, 4)))))

        assertNull(assertNotNull(rows.select(pass, token)).denseRows)
    }
}
