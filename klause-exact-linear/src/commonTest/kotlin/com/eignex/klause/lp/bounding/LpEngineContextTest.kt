package com.eignex.klause.lp.bounding

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boundedLpEngineProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.EngineConstruction
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.RecordingLpEngineFactory
import com.eignex.klause.lp.engine.UnsolvedLp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.time.Duration.Companion.hours
import kotlin.time.TestTimeSource

class LpEngineContextTest {
    private val decline = LpCertificationPolicy { _, _ -> false }

    private fun metricSolver(
        workOps: Long = 0L,
        termination: LpFloatTermination? = null,
        pivots: Int = 0,
    ): LpSolver = object : UnsolvedLp() {
        override val lastMetrics = LpSolveMetrics(workOps = workOps, pivots = pivots)
        override val lastTermination = termination
        override val lastPivots = pivots
    }

    private fun budgetedEngine(
        sink: SolveStatsSink,
        plan: LpPlan = LpPlan(bounding = true),
        budgetMillis: Long = 4L,
    ): LpEngine {
        val problem = boundedLpEngineProblem()
        return LpEngine(
            problem,
            LinearObjective(intCoefficients = LongArray(problem.numIntVars)),
            LpParams(lpPlan = plan, solveBudgetMillis = budgetMillis),
            sink,
        )
    }

    @Test
    fun `unfunded component reuse leaves node queries without a float allowance`() {
        val problem = boundedLpEngineProblem()
        val factory = RecordingLpEngineFactory()
        LpEngine(problem, LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L)),
            LpParams(lpPlan = LpPlan(bounding = true, probe = false, rootCutHarvest = false),
                cancellation = ExecutionControl.until(TestTimeSource().markNow() + 1.hours)),
            SolveStatsSink("component-funding-decline"), LpSolveContext(factory, decline)).use { engine ->
            assertFalse(engine.pruneNode(PropagationSession(problem), 1.5, -1, true))
        }

        assertNull(factory.floatAllowances.single())
    }

    @Test
    fun `a node owner costing more than one query budget should still be built`() {
        val problem = boundedLpEngineProblem()
        val factory = RecordingLpEngineFactory()
        val tuning = LpTuning(bounding = LpBoundingTuning(minNodeWorkOps = 1L, initialNodeWorkOps = 1L))
        LpEngine(problem, LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L)),
            LpParams(lpPlan = LpPlan(bounding = true, probe = false, rootCutHarvest = false),
                cancellation = ExecutionControl.until(TestTimeSource().markNow() + 1.hours)).withTuning(tuning),
            SolveStatsSink("costly-node-owner"), LpSolveContext(factory, decline)).use { engine ->
            engine.pruneNode(PropagationSession(problem), 1.5, -1, true)
        }

        assertEquals(1L, factory.calls.single { it.kind == EngineConstruction.PERSISTENT }.workLimit)
    }

    @Test
    fun `adaptive node queries should grow only a pivoting work stop without a point`() {
        for (termination in LpFloatTermination.entries + listOf(null)) {
            for (pivots in listOf(0, 1)) {
                budgetedEngine(
                    SolveStatsSink(backend = "interrupted-root"),
                    LpPlan(bounding = true, boundMaxDepth = 0),
                    budgetMillis = 30_000L,
                ).use { engine ->
                    val before = engine.nodeWorkBudget()

                    engine.observeNodeWorkStop(metricSolver(termination = termination, pivots = pivots))

                    val grows = termination == LpFloatTermination.WORK && pivots > 0
                    assertEquals(if (grows) before * 2 else before, engine.nodeWorkBudget(),
                        "$termination pivots=$pivots")
                }
            }
        }
    }

    @Test
    fun `sliced LP queries should cap numerical work independently of component preparation`() {
        for (cutoff in listOf(Double.POSITIVE_INFINITY, 100.0)) {
            val problem = boundedLpEngineProblem()
            val factory = RecordingLpEngineFactory()
            val params = BacktrackParams(
                randomSeed = 0L,
                relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, rootCutHarvest = false)),
                objectiveBoundSupplier = { cutoff },
            )
            val solver = BacktrackSolver.withLp(problem.bake(), LpSolveContext(factory, decline))

            solver.resumable(LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L)), params).use { search ->
                while (factory.floatAllowances.isEmpty() && !search.isDone) {
                    search.runSlice(ExecutionControl.Never, 1_000L, 64L) {}
                }
            }

            assertNotNull(factory.floatAllowances.first())
        }
    }

    @Test
    fun `leaf certification should report unbounded only with a ray the factors keep`() {
        // r >= 0 with no row above it: minimizing -r descends without limit, minimizing nothing does not.
        val problem = realProblem(
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 1L),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val cases = listOf(doubleArrayOf(-1.0) to LpVerdict.UNBOUNDED, doubleArrayOf(0.0) to LpVerdict.ATTAINED_OPTIMUM)
        for ((costs, verdict) in cases) {
            val engine = LpEngine(
                problem,
                LinearObjective(realCoefficients = costs),
                LpParams(lpPlan = LpPlan(bounding = true, realResidual = true)),
                SolveStatsSink(backend = "leaf-unbounded"),
                LpSolveContext.Production,
                exactCertifier = ExactLpCertifier(LpSolveContext.Production),
            )

            val leaf = engine.use { it.leafCertify(PropagationSession(problem)) }

            assertEquals(verdict, leaf.verdict)
            assertEquals(verdict == LpVerdict.UNBOUNDED, leaf.direction != null)
        }
    }

    @Test
    fun `leaf certification should accept numerical refutations only for tolerance requests`() {
        val problem = realProblem(
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(3.0), intArrayOf(0), LinearOp.GE, 4L),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        for (numerical in listOf(false, true)) {
            val context = LpSolveContext(certificationPolicy = decline, numericalDeductions = numerical)
            LpEngine(problem, LinearObjective(realCoefficients = doubleArrayOf(0.0)),
                LpParams(lpPlan = LpPlan(bounding = true, realResidual = true)),
                SolveStatsSink("numerical-leaf-refutation"), context,
                exactCertifier = ExactLpCertifier(context)).use { engine ->
                val result = engine.leafCertify(PropagationSession(problem), toleranceCheck = { true })

                assertEquals(if (numerical) LpVerdict.INFEASIBLE else LpVerdict.INDETERMINATE, result.verdict)
            }
        }
    }

    @Test
    fun `leaf certification should report an accepted float optimum as a tolerance optimum`() {
        // 3x = 1 with x in [0, 2], minimizing x; every exact certifier is vetoed, so only float evidence can decide.
        val problem = realProblem(
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(3.0), intArrayOf(0), LinearOp.EQ, 1L),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val context =
            LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false }, numericalDeductions = true)
        val engine = LpEngine(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            LpParams(lpPlan = LpPlan(bounding = true, realResidual = true)),
            SolveStatsSink(backend = "leaf-tolerance"),
            context,
            exactCertifier = ExactLpCertifier(context),
        )

        val leaf = engine.use { it.leafCertify(PropagationSession(problem), toleranceCheck = { true }) }

        assertEquals(LpVerdict.TOLERANCE_OPTIMUM, leaf.verdict)
        assertEquals(1.0 / 3.0, leaf.reals.single(), 1e-12)
    }
}
