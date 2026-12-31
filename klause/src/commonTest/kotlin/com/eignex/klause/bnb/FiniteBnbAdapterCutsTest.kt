package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.tableauEngineFactory
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource
import kotlin.time.TimeSource

class FiniteBnbAdapterCutsTest {
    @Test
    fun `root cuts defer to next slice instead of aborting permanently when slice expires`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.AGGRESSIVE)
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L,
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY,
                estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))

            // Slice 1 arrives at separateRootCuts with an already-expired slice stop -> defers once (paused).
            val expiredSlice = ExecutionControl { true }
            val deferred = assertIs<BnbNodeLpResult.Indeterminate>(it.separateRootCuts(root, lp, expiredSlice))
            assertTrue(deferred.paused, "expected root cuts to pause for next slice when slice budget expired")

            // Slice 2 runs with fresh budget -> deferred root cuts strictly tighten the root LP bound.
            val tightened = assertIs<BnbNodeLpResult.Optimal>(it.separateRootCuts(root, lp, ExecutionControl.Never))
            assertTrue(
                tightened.objective > lp.objective + 1e-6,
                "expected deferred root cuts to tighten root LP bound above ${lp.objective}, " +
                    "got ${tightened.objective}",
            )
        }
    }

    @Test
    fun `tree node cuts tighten child nodes without leaking local cuts across sibling branches`() {
        // Branching on x0 splits into two subproblems; child x0 = 0 exposes 2*x1 + 2*x2 <= 3 (tightened by
        // local cut x1 + x2 <= 1) while sibling x0 = 1 allows x1 + x2 = 2 via 2*x1 + 2*x2 - 2*x0 <= 3.
        val problem = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear(intArrayOf(-2, 2, 2), intArrayOf(0, 1, 2), LinearOp.LE, 3),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(5L, -2L, -2L))
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val bnbConfig = BnbConfig(
            rootCutRounds = false,
            tuning = BnbTuning(nodeCutMaxDepth = 4, nodeCutFullDepth = 2, nodeCutCadence = 1L, nodeCutMaxCuts = 4),
        ).withLpTolerances()
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = bnbConfig,
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            // Optimum is x0 = 0, x1 = 1, x2 = 0 (or x1 = 0, x2 = 1) with objective -2.
            assertEquals(-2.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `infeasible node and root cut separation survive lp row compaction`() {
        // Bounds-consistent in CP at x3 = 1, yet LP-infeasible since 2*(x0 + x1 + x2) >= 3 > 2.
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.LE, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1))
        val lpConfig = LpConfig(LpEmphasis.AGGRESSIVE)
        val open = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
            tuning = BnbTuning(
                nodeLpCompactRetiredRows = 1,
                inRootProbeCandidates = 0,
                inRootCutRoundsPerRestart = 1,
            ),
            lpTuning = LpTuning(cut = CutTuning(maxRootCutsPerRound = 1)),
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(open).adapter
        adapter.use {
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val rootLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            assertIs<BnbNodeLpResult.Optimal>(it.separateRootCuts(root, rootLp, ExecutionControl.Never))

            // Append scoped rows at depth 1, then run an in-root restart while they sit retired so
            // `separateStructuralCuts` binds `relaxation` above the post-compaction row count.
            val zero = ExactLpSide(ExactLpNumber.of(0L))
            val localRows = List(3) { col ->
                BnbLocalRow(
                    LpScopedRow(
                        id = 0L,
                        terms = ExactLpRowTerms.fromColumns(intArrayOf(col, 3)) { ExactLpNumber.of(1L) },
                        rhs = ExactLpNumber.of(2L),
                        logical = ExactLpColumn(ExactLpBounds(lower = zero), integral = false),
                        metadata = ExactLpRow(global = false),
                    ),
                )
            }
            val depthOne = BnbNode(
                id = 1L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(0, upper = false, 1L)),
                localRows = localRows,
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = rootLp.basis,
                branchColumn = 0,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(depthOne, ExecutionControl.Never))
            val rowsBeforeCompact = it.driver.solver.state.model.m

            it.onInRootRestart(ExecutionControl.Never)

            val sibling = BnbNode(
                id = 2L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(1, upper = false, 1L)),
                localRows = emptyList(),
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = null,
                branchColumn = 1,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(sibling, ExecutionControl.Never))

            val infeasibleNode = BnbNode(
                id = 3L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(3, upper = false, 1L)),
                localRows = emptyList(),
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = null,
                branchColumn = 3,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(infeasibleNode, ExecutionControl.Never))
            assertTrue(it.driver.solver.state.model.m < rowsBeforeCompact)

            assertIs<BnbNodeLpResult.Infeasible>(it.solveNodeLp(infeasibleNode, null, ExecutionControl.Never))
            it.onInRootRestart(ExecutionControl.Never)
        }
    }

    @Test
    fun `root cut rounds should tighten a numerical mip with open-sided continuous columns`() {
        // Compact 3-player, 2-bin max-min ball distribution:
        // min -z s.t. z - x_i <= 0, 2*x_i - sum_j y_{i,j} = 0, sum_i y_{i,j} = 2,
        // with open-above continuous z, x_i in [0, +inf) and binary y_{i,j} in [0, 1].
        // Root LP optimum is -2/3; integer optimum is -0.5.
        val factors = buildList {
            for (i in 0 until 3) {
                add(
                    Linear.real(
                        intArrayOf(),
                        doubleArrayOf(),
                        intArrayOf(0, i + 1),
                        doubleArrayOf(1.0, -1.0),
                        LinearOp.LE,
                        0.0,
                    ),
                )
                add(
                    Linear.real(
                        intArrayOf(i * 2, i * 2 + 1),
                        doubleArrayOf(-1.0, -1.0),
                        intArrayOf(i + 1),
                        doubleArrayOf(2.0),
                        LinearOp.EQ,
                        0.0,
                    ),
                )
            }
            for (j in 0 until 2) {
                add(Linear(intArrayOf(1, 1, 1), intArrayOf(j, 2 + j, 4 + j), LinearOp.EQ, 2))
            }
        }
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = Array(6) { IntDomain(0, 1) },
            factors = factors,
            numRealVars = 4,
            realLower = DoubleArray(4) { 0.0 },
            realUpper = DoubleArray(4) { Double.POSITIVE_INFINITY },
        ).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0, 0.0, 0.0, 0.0))
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val open = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(open).adapter
        adapter.use {
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val rootLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val tightened = assertIs<BnbNodeLpResult.Optimal>(
                it.separateRootCuts(root, rootLp, ExecutionControl.Never),
            )

            assertTrue(it.rootCutRoundsRun >= 1)
            assertTrue(it.rootCutsAddedCount >= 1)
            assertTrue(tightened.certifiedBound > rootLp.certifiedBound + 1e-3)
            assertTrue(tightened.certifiedBound <= -0.5 + 1e-6)
        }
    }

    @Test
    fun `root cuts resume across multiple expired slices after initial deferral and tighten the bound`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val lpTuning = LpTuning(cut = CutTuning(maxRootCutsPerRound = 1, defaultRootCutRounds = 4))
        fun openAdapter() = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(
            FiniteBnbAdapter.opening(
                problem = problem,
                objective = objective,
                params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(true),
                sink = SolveStatsSink(backend = "bnb"),
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {},
                stop = ExecutionControl.Never,
                lpTuning = lpTuning,
            ).complete(),
        ).adapter

        val (expectedBound, expectedRounds) = openAdapter().use { adapter ->
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val tightened = assertIs<BnbNodeLpResult.Optimal>(
                adapter.separateRootCuts(root, lp, ExecutionControl.Never),
            )
            assertTrue(
                adapter.rootCutRoundsRun > 1,
                "expected multiple root cut rounds, got ${adapter.rootCutRoundsRun}",
            )
            tightened.objective to adapter.rootCutRoundsRun
        }

        openAdapter().use { adapter ->
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val initialLp = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))

            // Two post-LP deferrals before cuts even begin must not abandon root cuts.
            assertTrue(adapter.deferRootCutsForNextSlice())
            assertTrue(adapter.deferRootCutsForNextSlice())

            var pausedSlices = 0
            var finalResult: BnbNodeLpResult.Optimal? = null
            var roundLimit = 1
            for (slice in 0 until 20) {
                val lp = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
                val sliceStop = ExecutionControl { adapter.rootCutRoundsRun >= roundLimit }
                when (val res = adapter.separateRootCuts(root, lp, ExecutionControl.Never, sliceStop)) {
                    is BnbNodeLpResult.Indeterminate -> {
                        assertTrue(res.paused, "expected paused deferral on slice $slice")
                        pausedSlices++
                        if (adapter.rootCutRoundsRun >= roundLimit) roundLimit++
                    }
                    is BnbNodeLpResult.Optimal -> {
                        finalResult = res
                        break
                    }
                    else -> error("unexpected root cut result $res")
                }
            }

            val tightened = assertIs<BnbNodeLpResult.Optimal>(finalResult)
            assertTrue(pausedSlices > 1, "expected multiple paused cut slices, got $pausedSlices")
            assertEquals(expectedRounds, adapter.rootCutRoundsRun)
            assertTrue(
                tightened.objective > initialLp.objective + 1e-6,
                "expected resumed root cuts to tighten bound above ${initialLp.objective}, got ${tightened.objective}",
            )
            assertEquals(expectedBound, tightened.objective, 1e-6)
        }
    }

    @Test
    fun `bnb engine resumes pending root cut rounds across logical slice deadlines`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val lpTuning = LpTuning(cut = CutTuning(maxRootCutsPerRound = 1, defaultRootCutRounds = 4))
        val backing = TestTimeSource()
        var expireOnFirstRootBound = true
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(
            FiniteBnbAdapter.opening(
                problem = problem,
                objective = objective,
                params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(true),
                sink = SolveStatsSink(backend = "bnb"),
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {
                    if (expireOnFirstRootBound) {
                        expireOnFirstRootBound = false
                        backing += 100.milliseconds
                    }
                },
                stop = ExecutionControl.Never,
                lpTuning = lpTuning,
            ).complete(),
        ).adapter

        // Expire slice 1 right after root LP publishes its bound, then expire each subsequent slice
        // once one more root cut round appends so BnbEngine must resume across multiple slices.
        var targetRound = 1
        val roundClock = object : TimeSource.WithComparableMarks {
            override fun markNow(): ComparableTimeMark = TriggeredMark(backing.markNow()) {
                if (!expireOnFirstRootBound && adapter.rootCutRoundsRun >= targetRound) {
                    backing += 100.milliseconds
                }
            }
        }

        adapter.use {
            val engine = BnbEngine(
                adapter = it,
                config = BnbConfig(rootCutRounds = true).withLpTolerances(),
                clock = roundClock,
            )
            engine.use { bnb ->
                var pausedSlices = 0
                var terminal: BnbTerminal? = null
                for (slice in 0 until 20) {
                    terminal = bnb.runSlice(ExecutionControl.Never, sliceMillis = 10L)
                    if (terminal != null) break
                    pausedSlices++
                    if (it.rootCutRoundsRun >= targetRound) targetRound++
                }
                val opt = assertIs<BnbTerminal.Optimal>(terminal)
                assertEquals(-2.0, opt.objective, 1e-6)
                assertTrue(pausedSlices > 1, "expected multiple deferred slices, got $pausedSlices")
                assertTrue(it.rootCutRoundsRun > 1, "expected resumed root cut rounds, got ${it.rootCutRoundsRun}")
                assertTrue(it.rootCutsAddedCount > 1, "expected resumed root cuts, got ${it.rootCutsAddedCount}")
            }
        }
    }

    @Test
    fun `root cuts yield after consecutive stalled slices while retaining pending cuts for later budget`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val tuning = BnbTuning(rootCutMaxStalledDeferrals = 3)
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(
            FiniteBnbAdapter.opening(
                problem = problem,
                objective = objective,
                params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(true),
                sink = SolveStatsSink(backend = "bnb"),
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {},
                stop = ExecutionControl.Never,
                tuning = tuning,
            ).complete(),
        ).adapter

        adapter.use {
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val expiredSlice = ExecutionControl { true }

            repeat(3) { attempt ->
                val deferred = assertIs<BnbNodeLpResult.Indeterminate>(it.separateRootCuts(root, lp, expiredSlice))
                assertTrue(deferred.paused, "expected pause on stalled slice ${attempt + 1}")
            }
            // Fourth stalled slice yields to branching without abandoning pending root cuts.
            val yielded = assertIs<BnbNodeLpResult.Optimal>(it.separateRootCuts(root, lp, expiredSlice))
            assertEquals(lp.objective, yielded.objective, 1e-9)
            assertTrue(it.shouldTriggerInRootRestart())

            // Once budget is available, pending root cuts still run and tighten the root bound.
            val tightened = assertIs<BnbNodeLpResult.Optimal>(
                it.separateRootCuts(root, lp, ExecutionControl.Never),
            )
            assertTrue(
                tightened.objective > lp.objective + 1e-6,
                "expected retained root cuts to tighten bound above ${lp.objective}, got ${tightened.objective}",
            )
            assertFalse(it.deferRootCutsForNextSlice())
        }
    }

    @Test
    fun `resumed root cuts preserve cumulative round and cut caps across slices`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val cutCap = 2
        val roundCap = 5
        val lpTuning = LpTuning(
            cut = CutTuning(maxRootCutsPerRound = 1, maxRootCuts = cutCap, defaultRootCutRounds = roundCap),
        )
        fun openAdapter() = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(
            FiniteBnbAdapter.opening(
                problem = problem,
                objective = objective,
                params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(true),
                sink = SolveStatsSink(backend = "bnb"),
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {},
                stop = ExecutionControl.Never,
                lpTuning = lpTuning,
            ).complete(),
        ).adapter

        val (expectedBound, expectedCuts, expectedRounds) = openAdapter().use { adapter ->
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val tightened = assertIs<BnbNodeLpResult.Optimal>(
                adapter.separateRootCuts(root, lp, ExecutionControl.Never),
            )
            Triple(tightened.objective, adapter.rootCutsAddedCount, adapter.rootCutRoundsRun)
        }

        openAdapter().use { adapter ->
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            var targetRound = 1
            var result: BnbNodeLpResult.Optimal? = null
            for (slice in 0 until 10) {
                val lp = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
                val sliceStop = ExecutionControl { adapter.rootCutRoundsRun >= targetRound }
                when (val step = adapter.separateRootCuts(root, lp, ExecutionControl.Never, sliceStop)) {
                    is BnbNodeLpResult.Indeterminate -> {
                        assertTrue(step.paused)
                        targetRound++
                    }
                    is BnbNodeLpResult.Optimal -> {
                        result = step
                        break
                    }
                    else -> error("unexpected root cut result $step")
                }
            }
            val tightened = assertIs<BnbNodeLpResult.Optimal>(result)
            assertTrue(adapter.rootCutsAddedCount in 1..cutCap)
            assertTrue(adapter.rootCutRoundsRun in 1..roundCap)
            assertEquals(expectedBound, tightened.objective, 1e-6)
            assertEquals(expectedCuts, adapter.rootCutsAddedCount)
            assertEquals(expectedRounds, adapter.rootCutRoundsRun)
            assertFalse(adapter.deferRootCutsForNextSlice())
        }
    }

    @Test
    fun `root bound and initial root cuts recover at in-root restart after root LP fallback`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.LE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 3), LinearOp.LE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.LE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1))
        var solveCalls = 0
        val factory = tableauEngineFactory { delegate, _ ->
            object : TableauCutSolver by delegate {
                private var forcedFallback = false
                override val lastTermination: LpFloatTermination?
                    get() = if (forcedFallback) LpFloatTermination.NUMERICAL else delegate.lastTermination

                override fun solve(warm: Basis?): FloatLpResult? {
                    if (solveCalls++ == 0) {
                        forcedFallback = true
                        return null
                    }
                    forcedFallback = false
                    return delegate.solve(warm)
                }
            }
        }
        val sink = SolveStatsSink(backend = "root-fallback-recovery")
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(
            FiniteBnbAdapter.opening(
                problem = problem,
                objective = objective,
                params = BacktrackParams(randomSeed = 1L),
                lpConfig = LpConfig.AUTO,
                solveContext = LpSolveContext(factory, numericalDeductions = true),
                sink = sink,
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {},
                stop = ExecutionControl.Never,
            ).complete(),
        ).adapter

        adapter.use {
            val config = BnbConfig(
                branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                rootCutRounds = true,
                inRootRestarts = true,
                tuning = BnbTuning(inRootRestartMinNodes = 1L),
            )
            BnbEngine(it, config).use { engine ->
                val terminal = assertIs<BnbTerminal.Optimal>(engine.run(ExecutionControl.Never))
                assertEquals(-1.0, terminal.objective, 1e-6)
                assertTrue(it.rootCutsAddedCount > 0, "expected initial root cuts to recover after fallback")
                val recordedRootBound = sink.snapshot().lp.rootBound
                assertTrue(recordedRootBound.isFinite(), "expected root bound to publish after fallback recovery")
                assertTrue(recordedRootBound > -2.0 + 1e-6, "expected recovered cuts to tighten root bound")
                assertTrue(recordedRootBound <= -1.0 + 1e-6)
            }
        }
    }

    @Test
    fun `root cuts should tighten non-binary slack knapsack and solve to exact optimum`() {
        // GeneralizedMKP shape: binary items x0..x4, bounded non-binary bin load w in [0, 10000],
        // sum w_i x_i - w <= 0, minimize -sum p_i x_i. Root LP gives -2500; integer optimum is -2000.
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1),
                IntDomain(0, 10_000),
            ),
            Linear(longArrayOf(4000, 4000, 4000, 4000, 4000, -1), intArrayOf(0, 1, 2, 3, 4, 5), LinearOp.LE, 0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1000, -1000, -1000, -1000, -1000, 0))
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val open = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(open).adapter
        adapter.use {
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val initialLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val tightened = assertIs<BnbNodeLpResult.Optimal>(
                it.separateRootCuts(root, initialLp, ExecutionControl.Never),
            )
            assertTrue(it.rootCutsAddedCount >= 1)
            assertTrue(
                tightened.certifiedBound > initialLp.certifiedBound + 100.0,
                "expected cover cut to tighten bound above ${initialLp.certifiedBound}, " +
                    "got ${tightened.certifiedBound}",
            )
            assertEquals(-2000.0, tightened.certifiedBound, 1e-6)
        }
    }

    @Test
    fun `structural root cuts obey minCutEfficacy floor`() {
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1),
                IntDomain(0, 10_000),
            ),
            Linear(longArrayOf(4000, 4000, 4000, 4000, 4000, -1), intArrayOf(0, 1, 2, 3, 4, 5), LinearOp.LE, 0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1000, -1000, -1000, -1000, -1000, 0))
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)

        fun runWithFloor(minEfficacy: Double): Pair<Double, Double> {
            val open = FiniteBnbAdapter.opening(
                problem = problem,
                objective = objective,
                params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(true),
                sink = SolveStatsSink(backend = "bnb"),
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {},
                stop = ExecutionControl.Never,
                lpTuning = LpTuning(cut = CutTuning(minCutEfficacy = minEfficacy)),
            ).complete()
            val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(open).adapter
            return adapter.use {
                val root = rootNode(id = 0L)
                assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
                val initialLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
                val after = assertIs<BnbNodeLpResult.Optimal>(
                    it.separateRootCuts(root, initialLp, ExecutionControl.Never),
                )
                initialLp.certifiedBound to after.certifiedBound
            }
        }

        val (initialAllowed, afterAllowed) = runWithFloor(1e-3)
        val (initialFiltered, afterFiltered) = runWithFloor(10.0)
        assertTrue(afterAllowed > initialAllowed + 100.0)
        assertEquals(initialFiltered, afterFiltered, 1e-6)
    }

    private class TriggeredMark(
        private val mark: ComparableTimeMark,
        private val onCheck: () -> Unit,
    ) : ComparableTimeMark {
        override fun elapsedNow(): Duration {
            onCheck()
            return mark.elapsedNow()
        }

        override fun plus(duration: Duration): ComparableTimeMark = TriggeredMark(mark + duration, onCheck)

        override fun minus(other: ComparableTimeMark): Duration = when (other) {
            is TriggeredMark -> mark - other.mark
            else -> mark - other
        }

        override fun compareTo(other: ComparableTimeMark): Int = when (other) {
            is TriggeredMark -> mark.compareTo(other.mark)
            else -> mark.compareTo(other)
        }

        override fun equals(other: Any?): Boolean = other is TriggeredMark && mark == other.mark

        override fun hashCode(): Int = mark.hashCode()
    }
}
