package com.eignex.klause.bnb

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull

class BnbEngineParallelTest {
    // Multi-constraint 0-1 packing MIP generating a non-trivial search tree for parallel stealing tests.
    @Test
    fun `shared tree preserves external cutoff dependency when a different worker exhausts the frontier`() {
        val shared = BnbSharedTree(concurrent = true)
        val cutoff = 5.0
        val workerA = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun externalIncumbentCutoff(): Double = cutoff
            override fun mayDependOnExternalCutoff(): Boolean = true
            override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome =
                if (node.depth > 0 && node.branchUpper) BnbPropagationOutcome.Infeasible()
                else BnbPropagationOutcome.Consistent()

            override fun relaxation(node: BnbNode): BnbNodeLpResult =
                BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(0.5), doubleArrayOf(), null, 1)

            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck =
                BnbIncumbentCheck.NeedsBranching()

            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(halfChild(0, upper = true), halfChild(0, upper = false))
        }
        val workerB = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun externalIncumbentCutoff(): Double = cutoff
            override fun mayDependOnExternalCutoff(): Boolean = false
            override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome =
                BnbPropagationOutcome.Infeasible()

            override fun relaxation(node: BnbNode): BnbNodeLpResult =
                BnbNodeLpResult.Infeasible(exactCertified = false)

            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck =
                BnbIncumbentCheck.Infeasible

            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
        }

        BnbEngine(workerA, firstFractional, shared.pseudocosts, shared = shared).use { engineA ->
            BnbEngine(workerB, firstFractional, shared.pseudocosts, shared = shared).use { engineB ->
                // Worker A expands root (2 children) and closes left child under a cutoff-dependent deduction.
                assertNull(engineA.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 2L))
                // Worker B (without external cutoff dependency) steals the remaining child and exhausts the tree.
                val terminal = engineB.run(ExecutionControl.Never)
                val exhausted = assertIs<BnbTerminal.ExhaustedByCutoff>(terminal)
                assertEquals(cutoff, exhausted.cutoff, 0.0)
            }
        }
    }
}
