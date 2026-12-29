package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FiniteExecutionTest {
    @Test
    fun `finite portfolio conversion should preserve a local search root proof`() {
        for (optimize in listOf(false, true)) {
            val problem = Problem.of(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0)), Clause(intArrayOf(1))))
            val objective = if (optimize) LinearObjective(boolWeights = longArrayOf(1)) else null
            val scenario = PortfolioScenario(1, 1, if (optimize) Kind.COP else Kind.CSP,
                EngineMix.LOCAL_SEARCH, seed = 17L, lpCeiling = LpConfig.OFF)

            val verdict = FinitePipeline.portfolioExecutor(problem.bake(), scenario, objective, null)
                .use { executor ->
                    if (optimize) executor.minimize().finitePortfolioVerdict()
                    else executor.solve().finitePortfolioVerdict()
                }

            assertEquals(FiniteSolveVerdict.UNSAT, verdict, "optimize=$optimize")
        }
    }

    @Test
    fun `a local search portfolio should preserve a root refutation without presolve`() {
        for (optimize in listOf(false, true)) {
            val problem = Problem.of(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0)), Clause(intArrayOf(1))))
            val shape = FiniteSolveShape(problem, optimize, false,
                if (optimize) LinearObjective(boolWeights = longArrayOf(1)) else null)
            val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
                shape, FiniteEngine.LOCAL_SEARCH, presolveConfig = PresolveConfig.NONE,
                randomSeed = 17L,
            )

            val completed = request.complete()

            assertEquals(FiniteSolveVerdict.UNSAT, completed.verdict, "optimize=$optimize")
            assertEquals(0.0, completed.stats.ls.moves.sum)
            assertNull(completed.terminationReason)
        }
    }

    @Test
    fun `an unfinished finite search should retain its fixed work stop`() {
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH)) {
            val shape = FiniteSolveShape(Problem.of(2, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(0, 2)))), false, false, null)
            val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
                shape, engine, presolveConfig = PresolveConfig.NONE,
                randomSeed = 17L, nodeBudget = NodeBudget(0L),
            )

            val completed = request.complete()

            assertEquals(FiniteSolveVerdict.UNKNOWN, completed.verdict, "$engine")
            assertEquals(TerminationReason.BudgetExhausted, completed.terminationReason, "$engine")
        }
    }

    @Test
    fun `fixed optimization should keep the annotated value order after a solution`() {
        val program = parseFlatZinc(
            "var 0..2: a; var 0..2: b; constraint int_lin_le([1,1], [a,b], 3); " +
                "solve :: int_search([a,b], input_order, indomain_max, complete) minimize a;",
        )
        val shape = FiniteSolveShape(program.problem, true, false, program.linearObjective(),
            searchHints = assertNotNull(program.searchHints))
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE,
        )
        val points = ArrayList<List<Long>>()

        FinitePipeline.solve(request, FiniteSolveCallbacks({ points += listOf(it.intValue(0), it.intValue(1)) }, {}))

        assertEquals(listOf(listOf(2L, 1L), listOf(1L, 2L), listOf(0L, 2L)), points.distinct())
    }

    @Test
    fun `unqualified fixed models should retain fifo scheduling`() {
        val starts = intArrayOf(0, 1)
        val durations = longArrayOf(2, 2)
        val resources = longArrayOf(1, 1)
        for ((optimize, factor) in listOf(
            false to Cumulative(starts, durations, resources, 1),
            true to null,
            true to Cumulative(starts, durations, resources, 1, presents = intArrayOf(0, 0)),
            true to Cumulative(starts, durations, resources, 2, capacityVar = 2),
            true to Cumulative(starts, durations, resources, 1, durationVars = intArrayOf(2, 2)),
            true to Cumulative(starts, durations, resources, 2, resourceVars = intArrayOf(2, 2)),
        )) {
            val problem = Problem.of(1, 3, Array(3) { if (it == 2) IntDomain(1, 2) else IntDomain(0, 4) },
                listOfNotNull(factor).toTypedArray())
            val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 0)).takeIf { optimize }

            val completed = plainRequest(problem, objective, FiniteEngine.FIXED).complete()

            assertTrue(completed.stats.search.learning.keys.none { it.startsWith("propagationSchedule") })
        }
    }

    @Test
    fun `Boolean proof controls should reach actual source portfolio probing`() {
        for ((enabled, options) in listOf(
            true to ExecutionOptions.parse(listOf("arms=2", "bt-arm=first-fail")),
            true to ExecutionOptions(ExecutionOption.arms(2),
                ExecutionOption.backtrackArmsByLabel(listOf("first-fail"))),
            false to ExecutionOptions.parse(listOf("arms=2", "bt-arm=clausal-balanced")),
            false to ExecutionOptions.parse(listOf("arms=2", "bt-arm=first-fail", "boolean-proof-tasks=false")),
            true to ExecutionOptions.parse(listOf("arms=2", "bt-arm=first-fail", "boolean-proof-tasks=true")),
            true to ExecutionOptions(ExecutionOption.arms(2),
                ExecutionOption.backtrackArmsByLabel(listOf("first-fail")), ExecutionOption.booleanProofTasks(true)),
        )) {
            val observations = booleanProof(eitherColumn(), options, NodeBudget(8))

            assertEquals(if (enabled) 1 else 0, observations.size)
            if (enabled) {
                assertNull(observations.single().decline)
                assertEquals(1, observations.single().probeSegments)
                assertEquals(0, observations.single().tasks)
                assertTrue(observations.single().workerWork >= observations.single().probeWork)
            }
        }
    }

    // Solves a satisfiable problem on the backtrack engine and returns what the Boolean proof tasks observed.
    private fun booleanProof(problem: Problem, options: ExecutionOptions, nodeBudget: NodeBudget? = null) =
        plainRequest(problem, null, FiniteEngine.BACKTRACK, options, nodeBudget).complete()
            .also { assertEquals(FiniteSolveVerdict.SAT, it.verdict) }.stats.portfolio.booleanProof

    private fun eitherColumn() = Problem.of(2, 0, emptyArray(), arrayOf(
        Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
    ))

    private fun clausalParityBase(): List<Clause> = (0 until 128).flatMap { row ->
        listOf(1, 2, 4, 7).map { mask ->
            Clause(IntArray(3) { Lit.make(row + 2 * (row / 16) + it, mask and (1 shl it) == 0) })
        }
    } + Clause(IntArray(8) { Lit.make(18 * it, true) })

    private fun clausalParityPortfolios(): List<Pair<FiniteEngine, ExecutionOptions>> = listOf(
        FiniteEngine.MIXED to ExecutionOptions().withTuning(listOf("portfolio.slice-work=1000")),
        FiniteEngine.BACKTRACK to ExecutionOptions(
            ExecutionOption.arms(2),
            ExecutionOption.backtrackArmsByLabel(listOf("first-fail")),
        ),
    )

    @Test
    fun `in-search parity should find valid witnesses for clausal parity models across portfolios`() {
        val satClauses = clausalParityBase() + Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true)))
        val satProblem = Problem.of(144, 0, emptyArray(), satClauses.toTypedArray())

        for ((engine, options) in clausalParityPortfolios()) {
            val samples = mutableListOf<Sample>()
            val completed = plainRequest(satProblem, null, engine, options, NodeBudget(5_000))
                .complete { samples += it }
            assertEquals(FiniteSolveVerdict.SAT, completed.verdict)
            assertTrue(samples.isNotEmpty())
            for (sample in samples) {
                assertEquals(satProblem.numBoolVars, sample.numBoolVars)
                assertTrue(satClauses.all { clause ->
                    clause.literals.any { Lit.evaluate(it, sample.boolValue(Lit.variable(it))) }
                })
            }
            assertTrue(completed.stats.portfolio.arms.all { it.faults == 0L && it.failures == 0L })
        }
    }

    @Test
    fun `in-search parity should prove unsat for inconsistent clausal parity models across portfolios`() {
        val unsatProblem = Problem.of(
            144,
            0,
            emptyArray(),
            (clausalParityBase() + listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
            )).toTypedArray(),
        )

        for ((engine, options) in clausalParityPortfolios()) {
            val completed = plainRequest(unsatProblem, null, engine, options, NodeBudget(5_000)).complete()
            assertEquals(FiniteSolveVerdict.UNSAT, completed.verdict)
            assertTrue(completed.stats.portfolio.arms.all { it.faults == 0L && it.failures == 0L })
        }
    }

    @Test
    fun `unsupported source models should keep ordinary solving and report only explicit task declines`() {
        for (explicit in listOf(false, true)) {
            val problem = Problem.of(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())
            val options = ExecutionOptions.parse(listOf("arms=2", "bt-arm=first-fail") +
                if (explicit) listOf("boolean-proof-tasks=true") else emptyList())

            val observations = booleanProof(problem, options)

            assertEquals(if (explicit) 1 else 0, observations.size)
            if (explicit) {
                assertEquals("model-ineligible", observations.single().decline)
                assertEquals(0, observations.single().tasks)
                assertEquals(0, observations.single().probeSegments)
            }
        }
    }

    @Test
    fun `Boolean proof controls should reject optimization`() {
        val optimizeRequest = requestsWithoutProofTasks("boolean-proof-tasks=true").single()

        assertFailsWith<PipelineConfigException> {
            FinitePipeline.solve(optimizeRequest, FiniteSolveCallbacks({}, {}))
        }
    }

    @Test
    fun `Boolean proof controls should accept parallel satisfaction`() {
        val parallelRequest = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            FiniteSolveShape(eitherColumn(), optimize = false, maximize = false, linearObjective = null),
            FiniteEngine.BACKTRACK,
            presolveConfig = PresolveConfig.NONE,
            cores = 2,
            executionOptions = ExecutionOptions.parse(
                listOf("arms=2", "bt-arm=first-fail", "boolean-proof-tasks=true"),
            ),
        )

        val completed = parallelRequest.complete()

        assertEquals(FiniteSolveVerdict.SAT, completed.verdict)
    }

    // Optimization cannot run Boolean proof tasks.
    private fun requestsWithoutProofTasks(vararg settings: String) =
        listOf(true to 1).map { (optimize, cores) ->
            val problem = Problem.of(2, 0, emptyArray(), emptyArray())
            val objective = LinearObjective(boolWeights = longArrayOf(1L, 0L)).takeIf { optimize }
            SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
                FiniteSolveShape(problem, optimize, false, objective), FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.NONE, cores = cores,
                executionOptions = ExecutionOptions.parse(settings.toList()),
            )
        }

    @Test
    fun `a mixed request with only heuristic arms should retain its resolved admission`() {
        val invocation = prepareSource(
            admitSmt("(declare-const b Bool) (assert b)").source, engine = FiniteEngine.MIXED,
        )
        val request = SourceExecutionRequest(invocation, ExecutionOptions(
            ExecutionOption.backtrackArms(0), ExecutionOption.localSearchArms(1), ExecutionOption.sourceArm(false),
        ))

        val result = SourceSetup.execute(request)
        val finite = assertFinite(result)

        assertEquals(false, finite.completeSearchAdmitted)
        assertEquals(false, result.completeSearchAdmitted)
        assertEquals(FiniteSolveVerdict.SAT, assertIs<FiniteSolveOutcome.Completed>(finite.outcome).verdict)
    }

    @Test
    fun `preparation diagnostics should have no resolved search admission`() {
        val invocation = prepareSource(admitSmt("(declare-const b Bool) (assert b)").source)
        val request = SourceExecutionRequest(invocation, ExecutionOptions(ExecutionOption.dryRunPresolve(true)))

        val result = SourceSetup.execute(request)
        val finite = assertFinite(result)

        assertIs<FiniteSolveOutcome.PreparedOnly>(finite.outcome)
        assertNull(finite.completeSearchAdmitted)
        assertNull(result.completeSearchAdmitted)
    }

    @Test
    fun `containing cancellation before preparation should not invent a worker admission`() {
        val invocation = prepareSource(
            admitSmt("(declare-const b Bool) (assert b)").source, engine = FiniteEngine.MIXED,
        )
        var cancelled = false
        val request = SourceExecutionRequest(invocation, ExecutionOptions(), cancellation =
            ExecutionControl { cancelled })
        cancelled = true

        val result = SourceSetup.execute(request)
        val finite = assertFinite(result)

        assertEquals(FiniteSolveVerdict.UNKNOWN, assertIs<FiniteSolveOutcome.Completed>(finite.outcome).verdict)
        assertNull(result.completeSearchAdmitted)
    }
}
