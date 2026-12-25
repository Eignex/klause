package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.lp.LpHints
import com.eignex.klause.backtrack.lp.lpBranchPick
import com.eignex.klause.backtrack.lp.rootCrashWorkLimit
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

class BacktrackTuningTest {
    @Test
    fun `root crash work limit should honor overridden crash work cap`() {
        assertEquals(25_000L, rootCrashWorkLimit(0L, crashWorkCap = 25_000L))
        assertEquals(25_000L, rootCrashWorkLimit(Long.MAX_VALUE, crashWorkCap = 25_000L))
        assertEquals(10L, rootCrashWorkLimit(80L, crashWorkCap = 25_000L))
    }

    @Test
    fun `clause primal should decline objectives exceeding tuned max cost variables`() {
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            ),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 0L))
        val declined = BacktrackSolver(problem).withTuning(
            BacktrackTuning.DEFAULT.copy(clausePrimalMaxCostVariables = 1),
        )
        val admitted = BacktrackSolver(problem).withTuning(
            BacktrackTuning.DEFAULT.copy(clausePrimalMaxCostVariables = 2),
        )

        assertNull(MonotoneClausePrimal.create(declined, objective, BacktrackParams(), ExecutionControl.Never))
        val primal = assertNotNull(
            MonotoneClausePrimal.create(admitted, objective, BacktrackParams(), ExecutionControl.Never),
        )
        primal.close()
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
