package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.RecordingLpEngineFactory
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.lp.engine.tableauEngineFactory
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.LP_WORK_PER_NODE
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ResumableMinimizeGuidanceTest {
    @Test
    fun `sliced root rounding should resume only while its LP allowance remains`() {
        val charged = 5_000L * LP_WORK_PER_NODE
        for (allowance in listOf(charged, 2L * charged)) {
            val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, arrayOf<Factor>(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            )).bake()
            val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
            var primalSolves = 0
            val factory = tableauEngineFactory { delegate, workLimit ->
                if (workLimit == 0L) return@tableauEngineFactory object : TableauCutSolver by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? = null
                }
                val first = primalSolves++ == 0
                object : TableauCutSolver by delegate {
                    override val lastTermination get() =
                        if (first) LpFloatTermination.CANCELLED else delegate.lastTermination
                    override val lastMetrics get() =
                        if (first) LpSolveMetrics(workOps = charged) else delegate.lastMetrics
                    override fun solve(warm: Basis?): FloatLpResult? {
                        if (!first) return if (warm == null) null else delegate.solve(warm)
                        val result = delegate.solve(warm) ?: return null
                        return FloatLpResult(result.basis, result.objective, result.duals, result.primal,
                            optimal = false)
                    }
                }
            }
            val params = BacktrackParams(
                randomSeed = 0L,
                maxDecisions = 0L,
                relaxation = LpBacktrackConfig(
                    lpPlan = LpPlan(bounding = true, probe = true, rootCutHarvest = false, rootMaxWork = allowance),
                ),
            )
            val offered = ArrayList<Sample>()

            BacktrackSolver.withLp(problem, LpSolveContext(factory)).resumable(objective, params).use { search ->
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 5_000L) { offered += it.sample }
                assertTrue(offered.isEmpty())
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 100_000L) { offered += it.sample }
            }

            if (allowance > charged) {
                assertEquals(listOf(1L, 0L), offered.single().ints.toList())
            } else {
                assertTrue(offered.isEmpty())
            }
        }
    }

    @Test
    fun `ordinary feasibility slices should bound root LP work resume one solver and publish continued bounds`() {
        val n = 32
        val problem = Problem(0, n, Array(n) { IntDomain(0, 1) },
            (0 until n).map { i -> Linear(intArrayOf(1, 1), intArrayOf(i, (i + 1) % n), LinearOp.GE, 1) }).bake()
        val objective = LinearObjective(intCoefficients = LongArray(n) { 1L })
        val factory = RecordingLpEngineFactory()
        val bounds = ArrayList<Double>()
        val offered = ArrayList<Sample>()
        val params = BacktrackParams(
            randomSeed = 0L,
            maxDecisions = 0L,
            relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, probe = true, rootCutHarvest = false)),
            objectiveLowerBoundSink = { bounds += it },
        )

        BacktrackSolver.withLp(problem, LpSolveContext(factory, numericalDeductions = true))
            .resumable(objective, params).use { search ->
                val stopAtPoint = ExecutionControl { offered.isNotEmpty() }
                search.runSlice(stopAtPoint, Long.MAX_VALUE, 1L) { offered += it.sample }
                assertTrue(offered.isEmpty())

                search.runSlice(stopAtPoint, Long.MAX_VALUE, 100_000L) { offered += it.sample }

                assertEquals(16L, offered.single().ints.sum())
                assertEquals(16.0, bounds.last())
                assertEquals(factory.calls.distinctBy { it.kind }.size, factory.calls.size)
            }
    }

    @Test
    fun `ordinary paused root cursors defer handoff while basic violations fall and hand off once stalled`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) },
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1))).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
        var pauses = 0
        // The root step works on a retained solver. One that never answers leaves the root to the paused cursor.
        val stepless = persistentEngineFactory { request ->
            object : PersistentLpSolver by request.production() {
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null
            }
        }
        val factory = object : LpEngineFactory by stepless {
            override fun newTableauSolver(
                model: LpModel, cancellation: ExecutionControl, iterationLimit: Int, workLimit: Long,
                trackDegeneracy: Boolean, pricing: LpPricingOptions, feasibilityTolerance: Double,
            ): TableauCutSolver {
                val delegate = ProductionLpEngineFactory.newTableauSolver(
                    model, cancellation, iterationLimit, workLimit, trackDegeneracy, pricing, feasibilityTolerance,
                )
                val optimalDuals = assertNotNull(delegate.solve()).duals.copyOf()
                return object : TableauCutSolver by delegate, ResumableLpSolver {
                    private var pausedWork = 0L
                    override val currentWork: Long get() = pausedWork
                    override val lastMetrics: LpSolveMetrics
                        get() = LpSolveMetrics(workOps = pausedWork, pivots = pauses)
                    override val trialProgress: Map<String, Long>
                        get() = mapOf(
                            "NumericalWork" to pausedWork,
                            "ProgressSamples" to pauses.toLong(),
                            "LastViolatedBasics" to if (pauses <= 1) 1L else 0L,
                            "ProgressPhaseDUAL" to 1L,
                        )

                    override fun pausedDualProposal(cancellation: ExecutionControl): DoubleArray? = when {
                        cancellation() -> null
                        pauses <= 1 -> DoubleArray(model.m)
                        else -> optimalDuals.copyOf()
                    }

                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = delegate.solve()

                    override fun openSolve(
                        allowance: LpFloatAllowance?, retainFundingStop: Boolean,
                    ): WorkCursor<FloatLpResult?> = WorkCursor {
                        while (true) {
                            pauses++
                            pausedWork += if (pauses == 1) 1_000L else 5_000L * LP_WORK_PER_NODE
                            pauseAt(pausedWork)
                        }
                        @Suppress("UNREACHABLE_CODE")
                        null
                    }
                }
            }
        }
        val published = ArrayList<Double>()
        val offered = ArrayList<Sample>()
        val params = BacktrackParams(
            randomSeed = 0L,
            maxDecisions = 16L,
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
            objectiveLowerBoundSink = published::add,
            relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, probe = true, rootCutHarvest = false)),
        )
        BacktrackSolver.withLp(problem, LpSolveContext(factory, numericalDeductions = true))
            .resumable(objective, params).use { search ->
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 5_000L) { offered += it.sample }
                assertTrue(offered.isEmpty())
                val deferredPauses = pauses

                var result: MinimizeResult? = null
                repeat(2) {
                    if (result == null) {
                        result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 5_000L) {
                            offered += it.sample
                        }
                    }
                }

                assertTrue(pauses > deferredPauses)
                assertEquals(1.0, published.last())
                assertEquals(listOf(listOf(0L, 1L), listOf(1L, 0L)), offered.map { it.ints.toList() })
                assertTrue(result is MinimizeResult.Optimal)
            }
    }

    @Test
    fun `unproductive root rounding skips feasibility pump and hands off to search`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) },
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1))).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
        var rootSolveRan = false
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newTableauSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                iterationLimit: Int,
                workLimit: Long,
                trackDegeneracy: Boolean,
                pricing: LpPricingOptions,
                feasibilityTolerance: Double,
            ): TableauCutSolver {
                val delegate = ProductionLpEngineFactory.newTableauSolver(
                    model, cancellation, iterationLimit, workLimit, trackDegeneracy, pricing, feasibilityTolerance,
                )
                return object : TableauCutSolver by delegate, ResumableLpSolver {
                    private var pausedWork = 0L
                    override val currentWork: Long get() = pausedWork
                    override val lastMetrics: LpSolveMetrics get() = LpSolveMetrics(workOps = pausedWork, pivots = 1)
                    override fun pausedDualProposal(cancellation: ExecutionControl): DoubleArray = DoubleArray(model.m)
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null
                    override fun solvePrimal(warm: Basis?): FloatLpResult? {
                        error("feasibility pump primal solve should not run after unproductive root rounding")
                    }

                    override fun openSolve(
                        allowance: LpFloatAllowance?,
                        retainFundingStop: Boolean,
                    ): WorkCursor<FloatLpResult?> = WorkCursor {
                        rootSolveRan = true
                        while (true) {
                            pausedWork += 5_000L
                            pauseAt(pausedWork)
                        }
                        @Suppress("UNREACHABLE_CODE")
                        null
                    }
                }
            }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            maxDecisions = 16L,
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
            relaxation = LpBacktrackConfig(
                lpPlan = LpPlan(bounding = true, probe = true, rootCutHarvest = false, rootMaxWork = 100_000L),
            ),
        )
        val lpTuning = LpTuning(bounding = LpBoundingTuning(rootRoundingUnproductiveWorkDivisor = 20L))
        BacktrackSolver.withLp(problem, LpSolveContext(factory, numericalDeductions = true), lpTuning = lpTuning)
            .resumable(objective, params).use { search ->
                val result = assertIs<MinimizeResult.Optimal>(
                    search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 5_000L) {},
                )
                assertEquals(1.0, result.objective, 1e-9)
                assertTrue(rootSolveRan)
            }
    }
}
