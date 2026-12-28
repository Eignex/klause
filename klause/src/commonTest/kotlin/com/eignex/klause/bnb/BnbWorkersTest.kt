package com.eignex.klause.bnb

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.AtomicCells
import com.eignex.util.concurrent.executionScope
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame

class BnbWorkersTest {
    @Test
    fun `a narrow first descent can widen without losing or repeating queued siblings`() {
        val visits = AtomicCells.newLongArray(4)
        executionScope(3) { scope ->
            BnbWorkers<BnbTheoryAdapter>(BnbConfig(keepPlungeOnPause = true), scope) { _, _ ->
                object : BnbTheoryAdapter {
                    override val integralObjective = false
                    override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()
                    override fun beforeEvaluation(node: BnbNode, stop: ExecutionControl): BnbBranch? =
                        if (node.depth > 0) null else BnbBranch(
                            List(4) { BnbBranchChild(adapterState = it, preferred = it == 3) }, BnbBranchSource.ADAPTER,
                        )

                    override fun evaluateNode(
                        node: BnbNode, stop: ExecutionControl, shouldPause: (() -> Boolean)?,
                    ): BnbNodeEvaluation {
                        visits.add(node.adapterState as Int, 1)
                        return BnbNodeEvaluation.Refuted()
                    }
                }
            }.use { frontier ->
                var waves = 0
                assertNull(frontier.advance(ExecutionControl.Never, expired = { ++waves == 2 }, widthLimit = { 1L }))
                assertEquals(1, frontier.lanes.size)
                assertEquals(1L, visits.load(3))
                assertIs<BnbTerminal.Infeasible>(frontier.advance(ExecutionControl.Never))
                assertEquals(3, frontier.lanes.size)
                for (i in 0..3) assertEquals(1L, visits.load(i))
            }
        }
    }

    @Test
    fun `a paused child retains its owner and blocks exhaustion after its sibling closes`() {
        val closed = AtomicCells.newLongArray(2)
        var owner: BnbTheoryAdapter? = null
        executionScope(2) { scope ->
            BnbWorkers<BnbTheoryAdapter>(BnbConfig(), scope) { _, _ ->
                object : BnbTheoryAdapter {
                    override val integralObjective = false
                    override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

                    override fun beforeEvaluation(node: BnbNode, stop: ExecutionControl): BnbBranch? =
                        if (node.depth > 0) null else BnbBranch(
                            List(2) { BnbBranchChild(adapterState = it) }, BnbBranchSource.ADAPTER,
                        )

                    override fun evaluateNode(
                        node: BnbNode, stop: ExecutionControl, shouldPause: (() -> Boolean)?,
                    ): BnbNodeEvaluation {
                        val branch = node.adapterState as Int
                        if (branch == 0) {
                            if (owner == null) {
                                owner = this
                                return BnbNodeEvaluation.Paused()
                            }
                            assertSame(owner, this)
                        }
                        closed.add(branch, 1)
                        return BnbNodeEvaluation.Refuted()
                    }
                }
            }.use { frontier ->
                assertNull(frontier.advance(ExecutionControl.Never, expired = { true }))
                assertNull(frontier.advance(ExecutionControl.Never, expired = { true }))
                assertFalse(frontier.shared.isExhaustedIdle())
                assertEquals(1L, closed.load(1))
                assertIs<BnbTerminal.Infeasible>(frontier.advance(ExecutionControl.Never))
                assertEquals(1L, closed.load(0))
                assertEquals(1L, closed.load(1))
            }
        }
    }

    @Test
    fun `failed child closes every open adapter without returning a proof`() {
        val failure = IllegalStateException("node evaluation failed")
        val closed = mutableSetOf<Int>()
        val observed = assertFailsWith<IllegalStateException> {
            BnbEngine.runParallel(2) { index ->
                object : BnbTheoryAdapter, AutoCloseable {
                    override val integralObjective = false
                    override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()
                    override fun evaluateNode(
                        node: BnbNode, stop: ExecutionControl, shouldPause: (() -> Boolean)?,
                    ): BnbNodeEvaluation = throw failure

                    override fun close() {
                        closed.add(index)
                    }
                }
            }
        }
        assertSame(failure, observed)
        assertEquals(setOf(0, 1), closed)
    }
}
