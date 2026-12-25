package com.eignex.klause.lp

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpWorkBudget
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRelaxationTuning
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpTuningTest {
    @Test
    fun `table hull projection should honor overridden max table tuples`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 3) },
            Table(
                intArrayOf(0, 1),
                longArrayOf(0L, 0L, 1L, 2L, 2L, 1L, 3L, 3L),
            ),
        ).bake()
        val session = PropagationSession(problem)

        val defaultRel = CpToLpRelaxation(problem, objective = null, tableHull = true).build(session)
        val cappedRel = CpToLpRelaxation(
            problem,
            objective = null,
            tableHull = true,
            lpTuning = LpTuning.DEFAULT.copy(maxTableTuples = 2),
        ).build(session)

        assertTrue(defaultRel.model.m > 0)
        assertEquals(0, cappedRel.model.m)
    }

    @Test
    fun `open bound tightening should honor overridden max side solves`() {
        val declared = arrayOf(OpenIntBounds(0L, null), OpenIntBounds(0L, null))
        val rows = listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5))

        val defaultResult = tightenOpenIntBounds(
            declared,
            rows,
            cancellation = ExecutionControl.Never,
            tuning = LpTuning.DEFAULT.copy(fbbtMaxPasses = 0),
        )
        val cappedResult = tightenOpenIntBounds(
            declared,
            rows,
            cancellation = ExecutionControl.Never,
            tuning = LpTuning.DEFAULT.copy(fbbtMaxPasses = 0, obbtMaxSideSolves = 0),
        )

        assertEquals(5L, defaultResult.bounds[0].hi)
        assertNull(cappedResult.bounds[0].hi)
    }

    @Test
    fun `exact bound refutation should honor overridden max rounds`() {
        val declared = arrayOf(OpenIntBounds(0L, null), OpenIntBounds(0L, null))
        val rows = listOf(
            Linear(intArrayOf(-1), intArrayOf(0), LinearOp.LE, -2),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
        )

        val defaultRefuted = exactBoundsInfeasible(declared, rows, ExecutionControl.Never)
        val cappedRefuted = exactBoundsInfeasible(
            declared,
            rows,
            ExecutionControl.Never,
            tuning = LpTuning.DEFAULT.copy(maxRefutationRounds = 0),
        )

        assertTrue(defaultRefuted)
        assertFalse(cappedRefuted)
    }

    @Test
    fun `lp work budget should honor overridden degenerate share`() {
        val defaultBudget = LpWorkBudget(minOps = 10_000L, maxOps = 1_000_000L, initialOps = 200_000L)
        val lenientBudget = LpWorkBudget(
            minOps = 10_000L,
            maxOps = 1_000_000L,
            initialOps = 200_000L,
            tuning = LpBoundingTuning.DEFAULT.copy(workBudgetDegenerateShare = 0.8),
        )

        defaultBudget.observe(reachedOptimum = false, degenerateColumns = 5, columns = 10, sizeBudget = 100_000L)
        lenientBudget.observe(reachedOptimum = false, degenerateColumns = 5, columns = 10, sizeBudget = 100_000L)

        assertTrue(defaultBudget.ops() < 200_000L)
        assertEquals(400_000L, lenientBudget.ops())
    }

    @Test
    fun `lp params should preserve tuning across copies and propagate into lp engine`() {
        val custom = LpTuning.DEFAULT.copy(
            bounding = LpBoundingTuning.DEFAULT.copy(minNodeWorkOps = 25_000L),
            cut = CutTuning.DEFAULT.copy(cutPoolMaxCuts = 128),
            relaxation = LpRelaxationTuning.DEFAULT.copy(maxCircuitArcs = 256),
        )
        val params = LpParams(lpPlan = LpPlan(bounding = true))
            .withTuning(custom)
            .withComponentReuseWorkHorizon(50_000L)
            .copy(lpPlan = LpPlan(bounding = true, cuts = true))
        val problem = intProblem(
            Array(2) { IntDomain(0, 5) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
        ).bake()

        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1L, 1L)),
            params,
            SolveStatsSink(backend = "test"),
        ).use { engine ->
            assertEquals(custom, engine.tuning)
            assertEquals(25_000L, engine.boundingTuning.minNodeWorkOps)
            assertEquals(128, engine.cutPool.maxCuts)
            assertEquals(256, engine.relaxationTuning.maxCircuitArcs)
        }
    }

    @Test
    fun `source execution should apply model facing lp tuning overrides end to end`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 5) },
            Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.GE, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L))
        val options = ExecutionOptions(ExecutionOption.seed(0L)).withTuning(
            listOf(
                "lp.max-table-tuples=512",
                "lp.ladder-warmup=32",
                "lp.min-node-work-ops=5000",
                "lp.cut-pool-rounds=4",
                "lp.cut-pool-max-cuts=512",
                "lp.default-root-cut-rounds=4",
                "lp.max-circuit-arcs=512",
            ),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
            ),
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, options))

        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        val rational = assertIs<SourceValue.Rational>(optimal.value)
        assertEquals(BigFraction.ofLong(3L), rational.value)
    }
}
