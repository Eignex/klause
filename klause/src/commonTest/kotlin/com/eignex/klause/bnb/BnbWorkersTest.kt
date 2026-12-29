package com.eignex.klause.bnb

import com.eignex.klause.result.TerminationReason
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
import kotlin.test.assertTrue

class BnbWorkersTest {
    @Test
    fun `active node work sees the shared terminal and preserves its reason`() {
        executionScope(2) { scope ->
            lateinit var tree: BnbSharedTree
            val adapter = object : BnbTheoryAdapter {
                override val integralObjective = false
                override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

                override fun evaluateNode(
                    node: BnbNode, stop: ExecutionControl, shouldPause: (() -> Boolean)?,
                ): BnbNodeEvaluation {
                    assertFalse(stop())
                    tree.finishStopped(TerminationReason.BudgetExhausted)
                    assertTrue(stop())
                    return BnbNodeEvaluation.Refuted()
                }
            }
            BnbWorkers<BnbTheoryAdapter>(BnbConfig(), scope) { _, _ -> adapter }.use { frontier ->
                tree = frontier.shared
                val result = assertIs<BnbTerminal.Stopped>(frontier.advance(ExecutionControl.Never))
                assertEquals(TerminationReason.BudgetExhausted, result.reason)
            }
        }
    }

    @Test
    fun `the warm start follows the preferred child and shares remaining siblings after its allowance`() {
        val visits = AtomicCells.newLongArray(4)
        executionScope(3) { scope ->
            val config = BnbConfig(preserveInitialPlunge = true)
            BnbWorkers<BnbTheoryAdapter>(config, scope, warmStartNodes = 3) { _, _ ->
                object : BnbTheoryAdapter {
                    override val integralObjective = false
                    override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

                    override fun beforeEvaluation(node: BnbNode, stop: ExecutionControl): BnbBranch? =
                        if (node.depth > 0) null else BnbBranch(
                            List(4) { BnbBranchChild(adapterState = it, preferred = it == 2) }, BnbBranchSource.ADAPTER,
                        )

                    override fun evaluateNode(
                        node: BnbNode, stop: ExecutionControl, shouldPause: (() -> Boolean)?,
                    ): BnbNodeEvaluation {
                        visits.add(node.adapterState as Int, 1)
                        return BnbNodeEvaluation.Refuted()
                    }
                }
            }.use { frontier ->
                assertNull(frontier.advance(ExecutionControl.Never, expired = { true }))
                assertNull(frontier.advance(ExecutionControl.Never, expired = { true }))
                assertEquals(listOf(0L, 0L, 1L, 0L), List(4) { visits.load(it) })
                assertNull(frontier.advance(ExecutionControl.Never, expired = { true }))
                assertIs<BnbTerminal.Infeasible>(frontier.advance(ExecutionControl.Never, expired = { true }))
                assertEquals(listOf(1L, 1L, 1L, 1L), List(4) { visits.load(it) })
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
