package com.eignex.klause.bnb

import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactEntries
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.round
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BnbEngineTest {
    @Test
    fun `external cutoff tighter than local incumbent returns ExhaustedByCutoff instead of false Optimal`() {
        var externalCutoff = Double.POSITIVE_INFINITY
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun externalIncumbentCutoff(): Double = externalCutoff
            override fun relaxation(node: BnbNode): BnbNodeLpResult = when {
                node.depth == 0 -> relaxationOptimum(8.0, doubleArrayOf(0.5))
                node.boundChanges.first().upper -> relaxationOptimum(15.0, doubleArrayOf(0.0))
                else -> relaxationOptimum(12.0, doubleArrayOf(1.0))
            }
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck {
                if (node.depth == 0) return BnbIncumbentCheck.NeedsBranching()
                // Left child gives local incumbent 15.0, then a peer publishes external cutoff 10.0.
                externalCutoff = 10.0
                return BnbIncumbentCheck.Feasible(result.objective, null, "w")
            }
            override fun children(node: BnbNode): List<BnbBranchChild> = listOf(
                halfChild(0, upper = true).copy(
                    boundChanges = listOf(BnbBoundChange(0, upper = true, 0L)),
                ),
                halfChild(0, upper = false).copy(
                    boundChanges = listOf(BnbBoundChange(0, upper = false, 1L)),
                ),
            )
        }
        val terminal = BnbEngine(adapter, firstFractional).run(ExecutionControl.Never)
        val exhausted = assertIs<BnbTerminal.ExhaustedByCutoff>(terminal)
        assertEquals(10.0, exhausted.cutoff, 1e-9)
        assertEquals(15.0, exhausted.incumbentObjective ?: Double.NaN, 1e-9)
    }

    @Test
    fun `optimality gap prune preserves gapClosed and gapFloor when sibling is infeasible`() {
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 2.0) {
            override fun closesGap(
                incumbent: Double,
                exactIncumbent: BigFraction?,
                bound: Double,
                exactBound: BigFraction?,
            ): Boolean = incumbent - bound <= 2.0
            override fun relaxation(node: BnbNode): BnbNodeLpResult = when (node.depth) {
                0 -> relaxationOptimum(5.0, doubleArrayOf(0.5))
                else -> when (node.branchColumn) {
                    0 -> relaxationOptimum(11.0, doubleArrayOf(0.0))
                    1 -> relaxationOptimum(9.5, doubleArrayOf(1.5))
                    else -> BnbNodeLpResult.Infeasible(exactCertified = false)
                }
            }
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                node.branchColumn == 0 -> BnbIncumbentCheck.Feasible(11.0, null, "w11")
                else -> BnbIncumbentCheck.NeedsBranching()
            }
            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(halfChild(0, upper = true), halfChild(1, upper = false), halfChild(2, upper = false))
        }
        val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(adapter, firstFractional).run(ExecutionControl.Never))
        assertTrue(opt.gapClosed)
        assertEquals(11.0, opt.objective, 1e-9)
        assertEquals(9.5, opt.dualBound, 1e-9)
    }

    @Test
    fun `accepting incumbent mid node preserves active node bound in global dual bound`() {
        var maxDualObservedDuringRoot = Double.NEGATIVE_INFINITY
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {
                if (bound > maxDualObservedDuringRoot) maxDualObservedDuringRoot = bound
            }
            override fun relaxation(node: BnbNode): BnbNodeLpResult = when {
                node.depth == 0 -> relaxationOptimum(4.0, doubleArrayOf(0.5))
                node.branchUpper -> relaxationOptimum(5.0, doubleArrayOf(0.5))
                else -> relaxationOptimum(8.0, doubleArrayOf(1.0))
            }
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                // Node with dualBound=5 finds heuristic incumbent 7.0 while sibling has dualBound=8 (pruned!).
                node.depth == 1 && node.branchUpper -> BnbIncumbentCheck.Feasible(7.0, null, "heur")
                else -> BnbIncumbentCheck.Feasible(result.objective, null, "leaf")
            }
            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOfNotNull(halfChild(0, upper = true), halfChild(0, upper = false).takeIf { node.depth == 0 })
        }
        val engine = BnbEngine(adapter, firstFractional.copy(plungeLimit = 1))
        // Step through root + first child (which accepts heuristic incumbent 7.0 while active dualBound is 5.0).
        engine.runSlice(ExecutionControl.Never, sliceNodes = 2L)
        assertTrue(engine.globalDualBound <= 5.0 + 1e-9, "globalDualBound ${engine.globalDualBound} jumped past 5.0")
        assertTrue(maxDualObservedDuringRoot <= 5.0 + 1e-9)
    }

    @Test
    fun `exhausted tree preserves bound pruning tolerance floor when node pruned below incumbent`() {
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult = when {
                node.depth == 0 -> relaxationOptimum(-10.0, doubleArrayOf(0.5))
                node.branchUpper -> relaxationOptimum(0.0, doubleArrayOf(0.0))
                else -> relaxationOptimum(-5e-5, doubleArrayOf(0.5))
            }
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                node.branchUpper -> BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, "opt", canCloseLeaf = true)
                else -> BnbIncumbentCheck.NeedsBranching()
            }
            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(halfChild(0, upper = true), halfChild(0, upper = false))
        }
        val opt = assertIs<BnbTerminal.Optimal>(
            BnbEngine(adapter, firstFractional.copy(boundPruningTolerance = 1e-4)).run(ExecutionControl.Never),
        )
        assertFalse(opt.gapClosed)
        assertEquals(0.0, opt.objective, 1e-12)
        assertEquals(-5e-5, opt.dualBound, 1e-12)
    }

    @Test
    fun `model cut separator keeps valid points when a mir row has a tiny negative coefficient`() {
        // Row 2 x0 - 1e-12 x1 <= 1 with x0 in [0, 1] int, x1 in [0, 1e12] real.
        // Feasible integer point: x0 = 1, x1 = 1e12 (2*1 - 1e-12*1e12 = 1 <= 1).
        // Any valid cut must be satisfied by (1.0, 1e12).
        val mirModel = exactModel(
            listOf(
                exactColumn(0L, 1L),
                ExactLpColumn(
                    ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)), ExactLpSide(ExactLpNumber.ofIeee(1e12))),
                    integral = false,
                ),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(exactEntries(2L), listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(-1e-12)))),
            rhs = longArrayOf(1L),
            costs = longArrayOf(-1L, 0L, 0L),
        )
        val mirCuts = numericalCuts(mirModel, doubleArrayOf(0.5, 0.0))
        for (cut in mirCuts) {
            var lhs = 0.0
            for (i in cut.columns.indices) {
                assertTrue(abs(cut.coefficients[i]) >= 1e-9, "Cut emitted subnormal/tiny coeff ${cut.coefficients[i]}")
                val xVal = if (cut.columns[i] == 0) 1.0 else 1e12
                lhs += cut.coefficients[i] * xVal
            }
            assertTrue(lhs <= cut.rhs + 1e-6, "MIR cut violated by valid point (1, 1e12): $lhs > ${cut.rhs}")
        }
    }

    @Test
    fun `model cut separator emits no subnormal coefficient for a term that rounds to zero`() {
        // Row 4 x0 + x1 + 4 x2 <= 5 with x0,x1,x2 in {0,1} and primal (0.75, 0, 0.5).
        // With d=4, scaled(x1)=0.25 <= f0=0.25 -> fl=0, extra=0: must NOT emit -4.9E-324 on x1.
        val zeroCoeffModel = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn(0L, 1L), exactColumn(0L, 1L), exactColumn(0L, integral = false)),
            matrix = listOf(exactEntries(4L), exactEntries(1L), exactEntries(4L)),
            rhs = longArrayOf(5L),
            costs = longArrayOf(-1L, 0L, -1L, 0L),
        )
        val zeroCuts = numericalCuts(zeroCoeffModel, doubleArrayOf(0.75, 0.0, 0.5))
        assertTrue(zeroCuts.isNotEmpty())
        for (cut in zeroCuts) {
            for (c in cut.coefficients) {
                assertTrue(abs(c) >= 1e-9, "MIR cut emitted subnormal/tiny coeff $c")
            }
        }
    }

    @Test
    fun `model cut separator does not round near integer zero half pairs`() {
        // Two near-integer rows: 0.99999996 x0 + x1 <= 100_000_000 and 0.99999996 x0 + x1 <= 100_000_001.
        // Sum has coeff 1.99999992 on x0 (strictly < 2!). Valid integer point: x0 = 100_000_001, x1 = 0.
        // {0,1/2}-CG must NOT round 1.99999992 up to 2 and cut off (100_000_001, 0).
        val zhModel = exactModel(
            listOf(
                exactColumn(0L, 200_000_000L),
                exactColumn(0L, 200_000_000L),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                listOf(
                    ExactLpEntry(0, ExactLpNumber.ofIeee(0.99999996)),
                    ExactLpEntry(1, ExactLpNumber.ofIeee(0.99999996)),
                ),
                listOf(ExactLpEntry(0, ExactLpNumber.of(1L)), ExactLpEntry(1, ExactLpNumber.of(1L))),
            ),
            rhs = longArrayOf(100_000_000L, 100_000_001L),
            costs = longArrayOf(-1L, -1L, 0L, 0L),
        )
        val zhCuts = numericalCuts(zhModel, doubleArrayOf(100_000_000.5, 0.0))
        for (cut in zhCuts) {
            var lhs = 0.0
            for (i in cut.columns.indices) {
                val xVal = if (cut.columns[i] == 0) 100_000_001.0 else 0.0
                lhs += cut.coefficients[i] * xVal
            }
            assertTrue(lhs <= cut.rhs + 1e-3, "Cut violated by valid point (100000001, 0): $lhs > ${cut.rhs}")
        }
    }

    @Test
    fun `plunge resumes after non stolen open heap pop once plunge limit is reached`() {
        val visited = ArrayList<String>()
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult {
                val label = node.adapterState as? String ?: "root"
                visited.add(label)
                return when (label) {
                    "root" -> relaxationOptimum(0.0, doubleArrayOf(0.5))
                    "A" -> relaxationOptimum(10.0, doubleArrayOf(0.5))
                    "A1" -> relaxationOptimum(10.0, doubleArrayOf(0.5))
                    "B" -> relaxationOptimum(1.0, doubleArrayOf(0.5))
                    else -> BnbNodeLpResult.Infeasible(exactCertified = false)
                }
            }

            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck {
                val label = node.adapterState as? String ?: "root"
                val children = when (label) {
                    "root" -> listOf(
                        BnbBranchChild(adapterState = "A", preferred = true, estimatedBound = 10.0),
                        BnbBranchChild(adapterState = "B", preferred = false, estimatedBound = 1.0),
                    )
                    "A" -> listOf(
                        BnbBranchChild(adapterState = "A1", preferred = true, estimatedBound = 10.0),
                        BnbBranchChild(adapterState = "A2", preferred = false, estimatedBound = 10.0),
                    )
                    "A1" -> listOf(
                        BnbBranchChild(adapterState = "A1L", preferred = true, estimatedBound = 10.0),
                        BnbBranchChild(adapterState = "A1R", preferred = false, estimatedBound = 10.0),
                    )
                    "B" -> listOf(
                        BnbBranchChild(adapterState = "B1", preferred = true, estimatedBound = 20.0),
                        BnbBranchChild(adapterState = "B2", preferred = false, estimatedBound = 5.0),
                    )
                    else -> return BnbIncumbentCheck.Infeasible
                }
                return BnbIncumbentCheck.NeedsBranching(BnbBranch(children, BnbBranchSource.ADAPTER))
            }

            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
        }

        val config = BnbConfig(
            branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
            plungeLimit = 2,
            rootCutRounds = false,
        )
        BnbEngine(adapter, config).use { engine ->
            assertIs<BnbTerminal.Infeasible>(engine.run(ExecutionControl.Never))
        }
        val bIndex = visited.indexOf("B")
        val b1Index = visited.indexOf("B1")
        assertTrue(bIndex >= 0, "expected B to be visited, got $visited")
        assertEquals(bIndex + 1, b1Index, "expected B to plunge directly into B1, got $visited")
    }

    private fun numericalCuts(model: ExactLpModel, primal: DoubleArray) = ModelCutSeparator.separate(
        exactModel = model,
        lpModel = null,
        basis = null,
        primal = primal,
        numericalMode = true,
        globalBoundsOnly = true,
    )

    // Minimize the sum of 20 integers in [0, 10] with 2 x_i + x_{i+1} >= 6 around a cycle: the optimum is 40.
    @Test
    fun `single indeterminate node LP or check keeps searching siblings instead of retiring the tree`() {
        for (mode in listOf("lp", "check", "node-cuts")) {
            var visitedRight = false
            var failedLeft = false
            val adapter = object : BnbLpAdapter {
                override val numColumns = 1
                override val integralObjective = true
                override val numericalMode = true
                override fun columnKind(column: Int) = BnbColumnKind.INTEGER
                override fun columnLower(column: Int) = 0.0
                override fun columnUpper(column: Int) = 1.0
                override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

                override fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl): BnbNodeLpResult {
                    if (node.depth == 0) {
                        return BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(0.5), doubleArrayOf(), null, 1)
                    }
                    val upper = node.boundChanges.single().upper
                    if (upper) {
                        if (mode == "lp") {
                            failedLeft = true
                            return BnbNodeLpResult.Indeterminate(reason = TerminationReason.RepresentationDeclined)
                        }
                        return BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(0.0), doubleArrayOf(), null, 1)
                    }
                    visitedRight = true
                    return BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(1.0), doubleArrayOf(), null, 1)
                }

                override fun separateNodeCuts(
                    node: BnbNode,
                    initial: BnbNodeLpResult.Optimal,
                    stop: ExecutionControl,
                ): BnbNodeLpResult {
                    if (mode == "node-cuts" && node.depth == 1 && node.boundChanges.single().upper) {
                        failedLeft = true
                        return BnbNodeLpResult.Indeterminate(reason = TerminationReason.RepresentationDeclined)
                    }
                    return initial
                }

                override fun checkPrimalPoint(
                    node: BnbNode,
                    result: BnbNodeLpResult.Optimal,
                    stop: ExecutionControl,
                ): BnbIncumbentCheck {
                    if (node.depth == 0) return BnbIncumbentCheck.NeedsBranching()
                    val upper = node.boundChanges.single().upper
                    if (upper && mode == "check") {
                        failedLeft = true
                        return BnbIncumbentCheck.Indeterminate(TerminationReason.RepresentationDeclined)
                    }
                    return BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, doubleArrayOf(result.primal[0]))
                }
            }
            BnbEngine(
                adapter,
                BnbConfig(branchingMode = BnbBranchingMode.FIRST_FRACTIONAL, rootCutRounds = false).withLpTolerances(),
            ).use { engine ->
                val terminal = engine.run(ExecutionControl.Never)
                assertTrue(failedLeft, "expected left child to trigger $mode indeterminate")
                val optimal = assertIs<BnbTerminal.Optimal>(terminal)
                assertEquals(0.0, optimal.objective, 1e-9)
                if (mode != "node-cuts") {
                    assertTrue(visitedRight, "expected sibling to run after $mode indeterminate")
                }
            }
        }
    }

    @Test
    fun `indeterminate non-closed node still explores siblings and retains their incumbent`() {
        var visitedRight = false
        val adapter = object : BnbLpAdapter {
            override val numColumns = 1
            override val integralObjective = true
            override val numericalMode = true
            override fun columnKind(column: Int) = BnbColumnKind.INTEGER
            override fun columnLower(column: Int) = 0.0
            override fun columnUpper(column: Int) = 1.0
            override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

            override fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl): BnbNodeLpResult {
                if (node.depth == 0) {
                    return BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(0.5), doubleArrayOf(), null, 1)
                }
                if (node.boundChanges.single().upper) {
                    return BnbNodeLpResult.Indeterminate(reason = TerminationReason.RepresentationDeclined)
                }
                visitedRight = true
                return BnbNodeLpResult.Optimal(1.0, 1.0, null, doubleArrayOf(1.0), doubleArrayOf(), null, 1)
            }

            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck {
                if (node.depth == 0) return BnbIncumbentCheck.NeedsBranching()
                return BnbIncumbentCheck.Feasible(1.0, BigFraction.ONE, doubleArrayOf(1.0))
            }
        }
        BnbEngine(
            adapter,
            BnbConfig(branchingMode = BnbBranchingMode.FIRST_FRACTIONAL, rootCutRounds = false).withLpTolerances(),
        )
            .use { engine ->
                val stopped = assertIs<BnbTerminal.Stopped>(engine.run(ExecutionControl.Never))
                assertTrue(visitedRight)
                assertEquals(TerminationReason.RepresentationDeclined, stopped.reason)
                assertEquals(1.0, stopped.incumbentObjective)
                assertEquals(0.0, stopped.dualBound, 1e-9)
            }
    }
}
