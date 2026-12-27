package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbSharedTreeTest {
    private val exactConfig = BnbConfig(
        branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
        rootCutRounds = false,
        boundPruningTolerance = 0.0,
    )

    private abstract class StubAdapter(
        override val numericalMode: Boolean = false,
    ) : BnbNodeAdapter {
        override val numColumns: Int = 1
        override val integralObjective: Boolean = false
        override fun columnKind(column: Int) = BnbColumnKind.INTEGER
        override fun columnLower(column: Int) = 0.0
        override fun columnUpper(column: Int) = 2.0
        override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()
        override fun createIntegerChildren(
            node: BnbNode,
            column: Int,
            value: Double,
            floorValue: Long,
            result: BnbNodeLpResult.Optimal,
            downEstimate: Double,
            upEstimate: Double,
            preferUpper: Boolean,
        ): List<BnbBranchChild> = children(node)

        open fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
    }

    private fun exactLp(bound: BigFraction, primalValue: Double): BnbNodeLpResult.Optimal =
        BnbNodeLpResult.Optimal(
            objective = bound.toDouble(),
            certifiedBound = bound.toDouble(),
            exactBound = bound,
            primal = doubleArrayOf(primalValue),
            duals = DoubleArray(0),
            basis = null,
            iterations = 1,
        )

    private fun branchChild(column: Int, upper: Boolean, preferred: Boolean = upper) = BnbBranchChild(
        preferred = preferred,
        branchColumn = column,
        branchUpper = upper,
        branchFraction = 0.5,
    )

    @Test
    fun `dual bound callback does not exceed known feasible objective when sibling LP proves higher bound`() {
        val observed = ArrayList<Pair<Double, BigFraction?>>()
        val adapter = object : StubAdapter() {
            override fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {
                observed.add(bound to exactBound)
            }

            override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult = when {
                node.depth == 0 -> exactLp(BigFraction.ZERO, 0.5)
                node.branchUpper -> exactLp(BigFraction.ofLong(5L), 0.0)
                else -> exactLp(BigFraction.ofLong(7L), 1.0)
            }

            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                node.branchUpper -> BnbIncumbentCheck.Feasible(5.0, BigFraction.ofLong(5L), "w5", canCloseLeaf = true)
                else -> BnbIncumbentCheck.NeedsBranching()
            }

            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(branchChild(0, upper = true), branchChild(0, upper = false))
        }

        val engine = BnbEngine(adapter, exactConfig)
        val terminal = engine.run(ExecutionControl.Never)

        val opt = assertIs<BnbTerminal.Optimal>(terminal)
        assertEquals(5.0, opt.objective, 0.0)
        assertEquals(BigFraction.ofLong(5L), opt.exactObjective)
        assertEquals(5.0, opt.dualBound, 0.0)
        assertEquals(BigFraction.ofLong(5L), opt.exactDualBound)
        assertTrue(engine.globalDualBound <= 5.0, "globalDualBound exceeded incumbent: ${engine.globalDualBound}")
        assertTrue(observed.isNotEmpty())
        for ((bound, exact) in observed) {
            assertTrue(bound <= 5.0, "dual bound callback exceeded feasible objective 5: $bound")
            if (exact != null) {
                assertTrue(exact <= BigFraction.ofLong(5L), "exact dual bound callback exceeded 5: $exact")
            }
        }
    }

    @Test
    fun `dual bound callback stays at gap pruned floor below incumbent when sibling LP proves higher bound`() {
        val observed = ArrayList<Pair<Double, BigFraction?>>()
        val gapLimit = BigFraction.of(bigIntOf(7L), bigIntOf(2L))
        val adapter = object : StubAdapter() {
            override fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {
                observed.add(bound to exactBound)
            }

            override fun closesGap(
                incumbent: Double,
                exactIncumbent: BigFraction?,
                bound: Double,
                exactBound: BigFraction?,
            ): Boolean = incumbent - bound <= 2.0

            override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult = when {
                node.depth == 0 -> exactLp(BigFraction.ZERO, 0.5)
                node.branchColumn == 0 -> exactLp(BigFraction.ofLong(5L), 0.0)
                node.branchColumn == 1 -> exactLp(gapLimit, 0.5)
                else -> exactLp(BigFraction.ofLong(7L), 1.0)
            }

            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                node.branchColumn == 0 ->
                    BnbIncumbentCheck.Feasible(5.0, BigFraction.ofLong(5L), "w5", canCloseLeaf = true)
                else -> BnbIncumbentCheck.NeedsBranching()
            }

            override fun children(node: BnbNode): List<BnbBranchChild> = listOf(
                branchChild(0, upper = true, preferred = true),
                branchChild(1, upper = false, preferred = false),
                branchChild(2, upper = false, preferred = false),
            )
        }

        val engine = BnbEngine(adapter, exactConfig)
        val terminal = engine.run(ExecutionControl.Never)

        val opt = assertIs<BnbTerminal.Optimal>(terminal)
        assertTrue(opt.gapClosed)
        assertEquals(5.0, opt.objective, 0.0)
        assertEquals(3.5, opt.dualBound, 0.0)
        assertEquals(gapLimit, opt.exactDualBound)
        assertTrue(engine.globalDualBound <= 3.5, "globalDualBound exceeded gap floor 3.5: ${engine.globalDualBound}")
        assertTrue(observed.isNotEmpty())
        for ((bound, exact) in observed) {
            assertTrue(bound <= 3.5, "dual bound callback exceeded gap floor 3.5: $bound")
            if (exact != null) {
                assertTrue(exact <= gapLimit, "exact dual bound callback exceeded gap floor 7/2: $exact")
            }
        }
    }

    @Test
    fun `external exact cutoff tighter than local objective with same double returns ExhaustedByCutoff`() {
        val localExact = BigFraction.ofLong(9_007_199_254_740_993L)
        val externalExact = BigFraction.ofLong(9_007_199_254_740_992L)
        assertEquals(localExact.toDouble(), externalExact.toDouble(), 0.0)

        var extCutoff = Double.POSITIVE_INFINITY
        var extExact: BigFraction? = null
        val adapter = object : StubAdapter() {
            override fun externalIncumbentCutoff(): Double = extCutoff
            override fun externalIncumbentExactCutoff(): BigFraction? = extExact

            override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult = when {
                node.depth == 0 -> exactLp(BigFraction.ZERO, 0.5)
                node.branchUpper -> exactLp(localExact, 0.0)
                else -> exactLp(externalExact, 0.5)
            }

            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck {
                if (node.depth == 0) return BnbIncumbentCheck.NeedsBranching()
                extCutoff = externalExact.toDouble()
                extExact = externalExact
                return BnbIncumbentCheck.Feasible(localExact.toDouble(), localExact, "local-worse", canCloseLeaf = true)
            }

            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(branchChild(0, upper = true), branchChild(0, upper = false))
        }

        val terminal = BnbEngine(adapter, exactConfig).run(ExecutionControl.Never)

        val exhausted = assertIs<BnbTerminal.ExhaustedByCutoff>(terminal)
        assertEquals(localExact, exhausted.exactIncumbentObjective)
        assertEquals(externalExact, exhausted.exactDualBound)
    }

    @Test
    fun `checkGapClosed rejects local witness when exact external cutoff is tighter at same double`() {
        val localExact = BigFraction.ofLong(9_007_199_254_740_993L)
        val externalExact = BigFraction.ofLong(9_007_199_254_740_992L)
        val shared = BnbSharedTree(boundPruningTolerance = 0.0)
        val slot = shared.registerWorker()
        val adapter = object : StubAdapter() {
            override fun externalIncumbentCutoff(): Double = externalExact.toDouble()
            override fun externalIncumbentExactCutoff(): BigFraction = externalExact
            override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl) = exactLp(externalExact, 0.0)
            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ) = BnbIncumbentCheck.NeedsBranching()
        }

        shared.claimNext(slot)
        shared.acceptIncumbent(localExact.toDouble(), localExact, "local-worse", adapter) { _, _, _, _ -> }
        shared.updateActiveBound(slot, localExact.toDouble(), localExact)
        shared.refreshDualBound(adapter)

        assertNull(shared.checkGapClosed(adapter))
    }

    @Test
    fun `local exact incumbent strictly better than applied external cutoff at same double returns Optimal`() {
        val externalExact = BigFraction.ofLong(9_007_199_254_740_993L)
        val localExact = BigFraction.ofLong(9_007_199_254_740_992L)
        assertEquals(localExact.toDouble(), externalExact.toDouble(), 0.0)

        val adapter = object : StubAdapter() {
            override fun externalIncumbentCutoff(): Double = externalExact.toDouble()
            override fun externalIncumbentExactCutoff(): BigFraction = externalExact

            override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult = when {
                node.depth == 0 -> exactLp(BigFraction.ZERO, 0.5)
                node.branchUpper -> exactLp(externalExact, 0.5)
                else -> exactLp(localExact, 1.0)
            }

            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                !node.branchUpper ->
                    BnbIncumbentCheck.Feasible(localExact.toDouble(), localExact, "local-better", canCloseLeaf = true)
                else -> BnbIncumbentCheck.NeedsBranching()
            }

            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(branchChild(0, upper = true), branchChild(0, upper = false))
        }

        val terminal = BnbEngine(adapter, exactConfig).run(ExecutionControl.Never)

        val opt = assertIs<BnbTerminal.Optimal>(terminal)
        assertEquals(localExact, opt.exactObjective)
        assertEquals("local-better", opt.witness)
    }
}
