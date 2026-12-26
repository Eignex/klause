package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.lp.LpHints
import com.eignex.klause.backtrack.lp.lpBranchPick
import com.eignex.klause.backtrack.selector.RegressionVariableSelector
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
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
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BacktrackTuningTest {
    @Test
    fun `backtrack solver should solve cleanly with overridden regression selector tuning`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 4) },
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.EQ, 6),
        ).bake()
        val tuned = BacktrackSolver(problem).withTuning(
            BacktrackTuning.DEFAULT.copy(
                regressionPropSquash = 4.0,
                regressionActivityDecay = 0.85,
                rootCrashWorkLimit = 25_000L,
            ),
        )
        val result = tuned.solve(
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = RegressionVariableSelector.linUcb(seed = 0L),
            ),
        )
        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals(6L, sat.assignment.intValue(0) + sat.assignment.intValue(1) + sat.assignment.intValue(2))
    }

    @Test
    fun `work funded clause primal should solve with tuned initial work and yield to traversal`() {
        val pairs = 6
        val problem = Problem(
            numBoolVars = 2 * pairs,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = Array(pairs) { index ->
                Clause(intArrayOf(Lit.make(2 * index, true), Lit.make(2 * index + 1, true)))
            },
        ).bake()
        val objective = LinearObjective(boolWeights = LongArray(2 * pairs) { if (it % 2 == 0) 1L else 0L })
        val deferred = BacktrackSolver(problem).withTuning(
            BacktrackTuning.DEFAULT.copy(clausePrimalInitialWork = 0L, clausePrimalWorkDivisor = 2L),
        )
        val result = deferred.minimize(
            objective,
            BacktrackParams(randomSeed = 0L, lubyRestartBase = 2L),
        )
        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(0.0, optimal.objectiveValue)

        val bounded = BacktrackSolver(problem).withTuning(
            BacktrackTuning.DEFAULT.copy(clausePrimalInitialWork = 1L, clausePrimalWorkDivisor = 4L),
        )
        bounded.resumable(objective, BacktrackParams(randomSeed = 0L)).use { search ->
            var terminal: MinimizeResult? = null
            var sawReseedable = false
            var slices = 0
            while (terminal == null && slices < 100) {
                terminal = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 4L) { }
                if ((search as? ReseedGuard)?.canReseed == true) sawReseedable = true
                slices++
            }
            assertTrue(sawReseedable)
            assertEquals(0.0, assertIs<MinimizeResult.Optimal>(terminal).objectiveValue)
        }
    }

    @Test
    fun `lp branch pick should skip when problem variables exceed tuned scan cap`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 5) },
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.GE, 3),
        ).bake()
        val hints = LpHints(problem.numIntVars, 0)
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L, 1L)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink("branch-scan-cap"),
        ).use { engine ->
            val session = PropagationSession(problem)
            val relaxation = assertNotNull(engine.lpRelaxer).build(session)
            hints.record(
                relaxation,
                DoubleArray(relaxation.model.n) { 0.5 },
                DoubleArray(relaxation.model.m),
            )

            val skipped = engine.lpBranchPick(
                session,
                hints,
                BacktrackTuning.DEFAULT.copy(lpBranchScanCap = 2),
            )
            val picked = engine.lpBranchPick(
                session,
                hints,
                BacktrackTuning.DEFAULT.copy(lpBranchScanCap = 4),
            )

            assertNull(skipped)
            assertNotNull(picked)
        }
    }

    @Test
    fun `lp branch pick should ignore variables below tuned min score`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 5) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
        ).bake()
        val hints = LpHints(problem.numIntVars, 0)
        LpEngine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1L, 1L)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink("branch-min-score"),
        ).use { engine ->
            val session = PropagationSession(problem)
            val relaxation = assertNotNull(engine.lpRelaxer).build(session)
            hints.record(
                relaxation,
                DoubleArray(relaxation.model.n) { 0.2 },
                DoubleArray(relaxation.model.m),
            )

            assertNull(engine.lpBranchPick(session, hints, BacktrackTuning.DEFAULT.copy(lpBranchMinScore = 0.25)))
            assertNotNull(engine.lpBranchPick(session, hints, BacktrackTuning.DEFAULT.copy(lpBranchMinScore = 0.1)))
        }
    }

    @Test
    fun `source execution should accept backtrack tuning overrides and solve identically`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 3L))
        val options = ExecutionOptions(ExecutionOption.seed(0L)).withTuning(
            listOf(
                "backtrack.learned-first-reduction-conflicts=400",
                "backtrack.root-literal-limit=4096",
                "backtrack.lp-branch-min-score=1e-8",
                "backtrack.pump-rounds=10",
            ),
        )
        for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.FIXED)) {
            val invocation = SourceSetup.prepare(
                SourceSetupRequest(
                    SourceAttachment(problem),
                    ExecutionOperation.OPTIMIZE,
                    engine,
                    objective,
                ),
            )
            val result = SourceSetup.execute(SourceExecutionRequest(invocation, options))
            val answer = assertIs<SourceAnswer.Optimal>(result.answer)
            val rational = assertIs<SourceValue.Rational>(answer.value)
            assertEquals(BigFraction.ofLong(10L), rational.value)
        }
    }
}
