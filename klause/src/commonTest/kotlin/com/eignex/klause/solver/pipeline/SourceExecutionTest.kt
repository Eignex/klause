package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceKind
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.prepareSourceExecution
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpExactCapture
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.Duration
import kotlin.time.Duration.Companion.seconds

class SourceExecutionTest {
    @Test
    fun `mixed observer attachment should preserve the quiet joint observer`() {
        val source = LinearSourceProblem(listOf(
            LinearSourceVariable("i", true, SemanticRational.ZERO, SemanticRational.ONE),
            LinearSourceVariable("r", false, SemanticRational.ZERO, SemanticRational.ONE),
        ), emptyList(), LinearSourceObjective(listOf(LinearSourceTerm(1, SemanticRational.ONE))))
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED))
        val observer: (String, Long, JointRepairObservation) -> Unit = { _, _, _ -> }
        val sessionObserver: (String, PropagationSession) -> Unit = { _, _ -> }
        val request = SourceExecutionRequest(invocation).withPortfolioSessionObserver(sessionObserver)
            .withPortfolioJointRepairObserver(observer)
            .withPortfolioLpQueryObserver { _, _, _ -> }.withPortfolioGuidanceObserver { _, _ -> }

        assertSame(observer, request.onPortfolioJointRepair)
        assertNotNull(request.onPortfolioLpQuery)
        assertNotNull(request.onPortfolioGuidance)
        assertSame(sessionObserver, request.withValidationCancellation(ExecutionControl.Never).onPortfolioSession)
    }

    @Test
    fun `mixed source observations should retain the selected native worker binding`() {
        val source = LinearSourceProblem(listOf(
            LinearSourceVariable("i", true, SemanticRational.ZERO, SemanticRational.ONE),
            LinearSourceVariable("r", false, SemanticRational.ZERO, SemanticRational.ONE),
            LinearSourceVariable("s", false, SemanticRational.ZERO, SemanticRational.ONE),
        ), listOf(LinearSourceRow(List(3) { LinearSourceTerm(it, SemanticRational.ONE) },
            lower = SemanticRational.ONE)),
            LinearSourceObjective(listOf(LinearSourceTerm(1, SemanticRational.ONE),
                LinearSourceTerm(2, SemanticRational.ONE))))
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED))
        val workers = mutableListOf<String>()
        val captures = mutableListOf<Pair<Long, ByteArray>>()
        val guidanceWorkers = mutableListOf<String>()
        val guidanceKinds = mutableListOf<PooledGuidanceKind>()
        val request = SourceExecutionRequest(invocation,
            SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioLpCeiling = LpConfig.OFF),
            ExecutionOptions.parse(listOf("bt-arm=conflictDriven", "bt=1", "ls=0")),
            presolveConfig = PresolveConfig.NONE, cores = 1).withPortfolioLpQueryObserver { worker, _, query ->
            workers += worker
            captures += query.pricing.tieSeed to assertNotNull(query.captureExactWithin(
                "source-query", 4096, 65_536, 4096, ExecutionControl.Never))
        }.withPortfolioGuidanceObserver { worker, observation ->
            guidanceWorkers += worker
            guidanceKinds += observation.kind
        }

        val result = assertIs<SourceExecutionResult.Finite>(SourceSetup.execute(request))

        assertEquals(FiniteSolveVerdict.OPTIMAL, assertIs<FiniteSolveOutcome.Completed>(result.result.outcome).verdict)
        assertTrue(workers.isNotEmpty())
        assertTrue(workers.all { it == "bt/conflictDriven" })
        assertEquals(workers.size, captures.size)
        assertTrue(guidanceWorkers.isNotEmpty())
        assertTrue(guidanceWorkers.all { it == "bt/conflictDriven" })
        assertTrue(PooledGuidanceKind.LOCAL in guidanceKinds)
        for ((seed, bytes) in captures) {
            val captured = LpExactCapture.decode(bytes)
            assertEquals("source-query", captured.settings.label)
            assertEquals(seed, captured.settings.seed)
            assertTrue(bytes.size <= 65_536)
        }
    }

    @Test
    fun `polynomial source encoder rebuilding should retain its containing work`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            Product.real(0, 0, 1),
        ), numRealVars = 2, realLower = doubleArrayOf(1.0, 1.0), realUpper = doubleArrayOf(1.0, 1.0))
        val original = source.pipelineRequest()
        val budget = PresolveBudget(1_000_000)
        val preparation = original.prepareSource(
            PresolveConfig.parse("off,+bve"), null, ExecutionControl.Never, ExecutionControl.Never, budget,
        )

        val prepared = original.afterSourcePreparation(preparation, ExecutionControl.Never)

        assertNotNull(prepared)
        assertTrue(preparation.changed)
        val stage = budget.preparationStages.single { it.stage == PresolvePreparationStage.SOURCE_ENCODER }
        assertTrue(stage.nativeWork > 0L)
        assertEquals(0L, stage.work)
    }

    @Test
    fun `polynomial source probing should reduce Booleans beside a nonlinear real factor`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            Product.real(0, 0, 1),
        ), numRealVars = 2, realLower = doubleArrayOf(1.0, 1.0), realUpper = doubleArrayOf(1.0, 1.0))
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        val budget = PresolveBudget(1_000_000)

        val result = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(SourceExecutionRequest(
            invocation, presolveConfig = PresolveConfig.parse("off,+probe-open"), presolveBudget = budget,
        )))

        assertTrue(assertIs<OpenTheoryResult.Sat>(result.result.result).assignment.boolValue(0))
        val stats = assertNotNull(result.result.result.stats.presolve)
        assertTrue(PresolvePass.PROBE_OPEN_RANGES.id in stats.passes)
        val effort = assertNotNull(stats.effort)
        assertEquals(budget.spent(), effort.work)
        assertEquals(budget.passCalls, effort.passCalls)
        assertTrue(assertNotNull(effort.rounds) > 0)
    }

    @Test
    fun `polynomial source rewrites should reconstruct the original Boolean assignment`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            Product.real(0, 0, 1),
        ), numRealVars = 2, realLower = doubleArrayOf(1.0, 1.0), realUpper = doubleArrayOf(1.0, 1.0))
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))

        val result = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(SourceExecutionRequest(
            invocation, presolveConfig = PresolveConfig.parse("off,+bve"),
        )))

        val point = assertIs<OpenTheoryResult.Sat>(result.result.result).assignment
        assertTrue(point.boolValue(0))
        assertEquals(BigFraction.ONE, assertNotNull(point.algebraicRealValue(0)).rational)
        assertTrue(assertNotNull(result.preparationStats).constraintsRemoved > 0)
    }

    @Test
    fun `polynomial optimization should publish reconstructed source incumbents`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            Product.real(0, 0, 1),
        ), numRealVars = 2, realLower = doubleArrayOf(1.0, 1.0), realUpper = doubleArrayOf(1.0, 1.0))
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
            objective = LinearObjective(boolWeights = longArrayOf(0, 1)), maximize = true,
        ))
        val points = mutableListOf<Sample>()

        val result = assertIs<SourceExecutionResult.Quadratic>(SourceSetup.execute(SourceExecutionRequest(
            invocation, presolveConfig = PresolveConfig.parse("off,+bve"),
        ), SourceExecutionCallbacks(onQuadraticIncumbent = { points += it.incumbent.sample })))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertTrue(optimum.incumbent.sample.boolValue(0))
        assertTrue(optimum.incumbent.sample.boolValue(1))
        assertTrue(points.isNotEmpty())
        assertTrue(points.all { it.boolValue(0) })
    }

    @Test
    fun `reconstructed polynomial witness checking should spend the containing native allowance`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            Product.real(0, 0, 1),
        ), numRealVars = 2, realLower = doubleArrayOf(1.0, 1.0), realUpper = doubleArrayOf(1.0, 1.0))
        val original = source.pipelineRequest()
        val preparation = original.prepareSource(PresolveConfig.parse("off,+bve"), null,
            ExecutionControl.Never, ExecutionControl.Never, null)
        val prepared = assertNotNull(original.afterSourcePreparation(preparation, ExecutionControl.Never))
        val sample = Sample(booleanArrayOf(false, false), LongArray(0), doubleArrayOf(1.0, 1.0),
            exactReals = listOf(BigFraction.ONE, BigFraction.ONE))
        val params = PolynomialTheoryParams(maximumWork = 1)
        val native = QuadraticNativeScope(params)

        val reconstructed = prepared.reconstructSource(sample, params, native.polynomial)

        assertTrue(preparation.changed)
        assertNull(reconstructed)
        assertTrue(native.work > 0)
        assertTrue(native.exhausted)
        assertEquals(TerminationReason.BudgetExhausted, params.sourceVerificationReason(native.polynomial))
    }

    @Test
    fun `open engines should decline a consistent row without a finite projection`() {
        val tiny = "(/ 1.0 1" + "0".repeat(400) + ".0)"
        val text = "(declare-const x Real) (assert (<= 0.0 x)) " +
            "(assert (>= (* $tiny x) 0.1))"
        val engines = listOf(
            FiniteEngine.BACKTRACK, FiniteEngine.MIXED, FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS,
        )
        for (engine in engines) {
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                SmtLib.parse(text).source, ExecutionOperation.SATISFY, engine,
            ))

            val result = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(SourceExecutionRequest(
                invocation, theory = TheoryParams(timeout = ExecutionControl.after(30.seconds)),
            )))

            val satisfy = assertIs<OpenTheoryExecution.Satisfy>(result.result)
            val outcome = assertIs<OpenTheoryResult.Unknown>(satisfy.result)
            assertEquals(TerminationReason.RepresentationDeclined, outcome.reason, "$engine")
        }
    }

    @Test
    fun `open source execution should retain an exhausted preparation allowance`() {
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SmtLib.parse("(declare-const x Real) (assert (> x 0))").source,
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        val budget = PresolveBudget(3).apply { charge(3) }

        val result = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(SourceExecutionRequest(
            invocation, presolveBudget = budget,
        )))

        val outcome = assertIs<OpenTheoryExecution.Satisfy>(result.result).result
        assertIs<OpenTheoryResult.Sat>(outcome)
        val effort = assertNotNull(assertNotNull(outcome.stats.presolve).effort)
        assertEquals(3L, effort.work)
        assertEquals(3L, effort.allowance)
        assertEquals(0, effort.rounds)
        assertTrue(effort.passCalls.isEmpty())
    }

    @Test
    fun `fixed source execution should reject parallel cores across source families`() {
        val sources = listOf(
            SourceExecutionKind.FINITE to "(declare-const b Bool) (assert b)",
            SourceExecutionKind.LINEAR to "(declare-const x Real) (assert (> x 0))",
            SourceExecutionKind.POLYNOMIAL to "(declare-const x Real) (assert (= (* x x) 2))",
            SourceExecutionKind.NONLINEAR_INTEGER to "(declare-const x Int) (assert (= (* x x) 2))",
            SourceExecutionKind.FUNCTIONS to "(declare-const x Real) (assert (= (sin x) 0))",
        ).map { (kind, text) -> kind to SmtLib.parse(text).source } +
            (SourceExecutionKind.LINEAR to SourceAttachment(
                LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
            ))
        for ((kind, source) in sources) {
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                source, ExecutionOperation.SATISFY, FiniteEngine.FIXED,
            ))
            assertEquals(kind, SourceSetup.executionKind(invocation))

            val failure = assertFailsWith<PipelineConfigException> {
                SourceExecutionRequest(invocation, cores = 2)
            }

            assertTrue("single-core" in assertNotNull(failure.message))
        }
    }

    @Test
    fun `finite optimization should retain native interruption after another invocation completes`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(Clause(
            intArrayOf(Lit.make(0, true), Lit.make(1, true)),
        )))
        val attachment = SourceAttachment(source)
        val objective = LinearObjective(boolWeights = longArrayOf(1, 2), constant = 7)
        val stopped = SourceSetup.prepare(SourceSetupRequest(
            attachment, ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK, objective,
        ))
        val completed = SourceSetup.prepare(SourceSetupRequest(
            attachment, ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK, objective,
        ))

        val first = assertIs<SourceExecutionResult.Finite>(SourceSetup.execute(SourceExecutionRequest(
            stopped, finiteRequest = { shape ->
                FiniteSolveRequest(shape, SourceFiniteControls.Backtrack(
                    BacktrackParams(maxDecisions = 2L, nativeSat = false),
                ))
            },
        )))
        val second = assertIs<SourceExecutionResult.Finite>(SourceSetup.execute(SourceExecutionRequest(
            completed, finiteRequest = { shape ->
                FiniteSolveRequest(shape, SourceFiniteControls.Backtrack(
                    BacktrackParams(),
                ))
            },
        )))

        val retained = assertIs<MinimizeResult.BestFound>(first.result.nativeSourceMinimum)
        assertEquals(TerminationReason.BudgetExhausted, retained.reason)
        val outcome = assertIs<FiniteSolveOutcome.Completed>(first.result.outcome)
        assertEquals(FiniteSolveVerdict.BEST_FOUND, outcome.verdict)
        assertEquals(retained.sample, outcome.bestSample)
        assertIs<MinimizeResult.Optimal>(second.result.nativeSourceMinimum)
        assertEquals(FiniteSolveVerdict.OPTIMAL, assertIs<FiniteSolveOutcome.Completed>(second.result.outcome).verdict)
        assertSame(stopped, first.invocation)
        assertSame(completed, second.invocation)
    }

    @Test
    fun `finite dispatch should retain source publication and native outcome`() {
        val source = Problem(0, 1, arrayOf(IntDomain(2, 2)), emptyArray())
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.MIXED,
            ),
        )
        val samples = mutableListOf<Sample>()

        val result = assertIs<SourceExecutionResult.Finite>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, finiteRequest = { shape ->
                    FiniteSolveRequest(
                        shape, FiniteEngine.MIXED, PresolveConfig.NONE, false, false, ExecutionControl.Never,
                        presolveBudget = null, cores = 1, executionOptions = ExecutionOptions.parse(emptyList()),
                        randomSeed = 17, defaultArms = 1, lpConfig = LpConfig.OFF,
                        zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                        solveBudgetMillis = null,
                        allSolutions = false,
                        solutionCap = null,
                        deadlineExceeded = { false },
                        onEvent = null, onPortfolioEvent = null,
                    )
                }),
                SourceExecutionCallbacks(finite = FiniteSolveCallbacks(samples::add, { samples += it.sample })),
            ),
        )

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.result.outcome)
        assertEquals(FiniteSolveVerdict.SAT, outcome.verdict)
        assertEquals(1L, outcome.solutions)
        assertEquals(2L, samples.last().intValue(0))
        assertSame(source.semantics, result.semantics)
        assertSame(invocation, result.invocation)
    }

    @Test
    fun `linear dispatch should retain exact source values and accepted publications`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            arrayOf(
                Linear(
                    intVars = intArrayOf(),
                    intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(3.0),
                    op = LinearOp.EQ,
                    bound = 1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0), constant = 7)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
            ),
        )
        val values = mutableListOf<SourceValue>()

        val result = assertIs<SourceExecutionResult.Linear>(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    finiteRequest = { error("an unused finite consumer was constructed") },
                ),
                SourceExecutionCallbacks(onLinearIncumbent = { values += it.value }),
            ),
        )

        val native = assertIs<OpenTheoryExecution.Optimize>(result.result)
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(native.result)
        val expected = BigFraction.ofLong(22) * BigFraction.ofLong(3).reciprocal()
        assertEquals(expected, optimum.value)
        assertEquals(expected, assertIs<SourceValue.Rational>(values.last()).value)
        assertNotNull(native.acceptedIncumbent)
        assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `polynomial dispatch should retain its native completion and resource telemetry`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            arrayOf(Product.real(0, 0, 1)),
            numRealVars = 2,
            realLower = doubleArrayOf(1.0, 1.0),
            realUpper = doubleArrayOf(1.0, 1.0),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )

        val result = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        val point = assertIs<OpenTheoryResult.Sat>(result.result.result).assignment
        assertEquals(BigFraction.ONE, assertNotNull(point.algebraicRealValue(0)).rational)
        assertEquals(BigFraction.ONE, assertNotNull(point.algebraicRealValue(1)).rational)
        assertTrue(result.result.stats.workSpent > 0)
        assertSame(source.semantics, result.result.result.semantics)
    }

    @Test
    fun `polynomial maximization should retain original objective direction and native optimum`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            arrayOf(Product.real(0, 0, 1)),
            numRealVars = 2,
            realLower = doubleArrayOf(1.0, 1.0),
            realUpper = doubleArrayOf(1.0, 1.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 1.0), constant = 7)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
                maximize = true,
            ),
        )

        val result = assertIs<SourceExecutionResult.Quadratic>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertEquals(BigFraction.ofLong(8), optimum.incumbent.value.rational)
        assertSame(objective, result.invocation.sourceObjective)
    }

    @Test
    fun `a stopped source invocation should not resume through fresh execution controls`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(1.0),
            realUpper = doubleArrayOf(1.0),
        )
        var stopped = false
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
                cancellation = ExecutionControl { stopped },
            ),
        )
        stopped = true

        val first = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(SourceExecutionRequest(invocation)))
        stopped = false
        val second = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        for (result in listOf(first, second)) {
            val native = assertIs<OpenTheoryExecution.Satisfy>(result.result)
            assertEquals(TerminationReason.Cancelled, assertIs<OpenTheoryResult.Unknown>(native.result).reason)
            assertSame(source.semantics, result.semantics)
        }
    }

    @Test
    fun `nonfinite enumeration should decline without constructing an execution consumer`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            emptyArray(),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.ENUMERATE,
                FiniteEngine.MIXED,
            ),
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            finiteRequest = { error("an incompatible finite consumer was constructed") }))

        assertEquals(TerminationReason.Unsupported, assertIs<SourceExecutionResult.Declined>(result).reason)
    }

    @Test
    fun `finite dispatch should reject a request bound to another source`() {
        val source = Problem(0, 1, arrayOf(IntDomain(2, 2)), emptyArray())
        val first = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            ),
        )
        val second = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            ),
        )

        assertFailsWith<IllegalArgumentException> {
            SourceSetup.execute(
                SourceExecutionRequest(first, finiteRequest = {
                    FiniteSolveRequest(
                        second.finiteShape(), FiniteEngine.FIXED, PresolveConfig.NONE,
                        false, false, ExecutionControl.Never, presolveBudget = null, cores = 1,
                        executionOptions = ExecutionOptions.parse(emptyList()), randomSeed = 17,
                        defaultArms = 1, lpConfig = LpConfig.OFF,
                        zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                        solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                        deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                    )
                }),
            )
        }
    }

    @Test
    fun `a refused complete route should retain its source checked heuristic witness`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 0), IntDomain(0, 2)),
            arrayOf(AllDifferent(intArrayOf(0, 1), 0, 3)),
            openIntHi = booleanArrayOf(false, true),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                FiniteEngine.LOCAL_SEARCH,
                providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
                    if (factor is AllDifferent) Encoder(EncoderSupport.UNSUPPORTED)
                    else BuiltInEncoderProvider.select(factor, target)
                }),
            ),
        )
        assertEquals(SourceExecutionKind.HEURISTIC, SourceSetup.executionKind(invocation))

        val result = assertIs<SourceExecutionResult.Linear>(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    theory = TheoryParams(maxFlips = 32, randomSeed = 17),
                ),
            ),
        )

        val native = assertIs<OpenTheoryExecution.Satisfy>(result.result)
        val point = assertIs<OpenTheoryResult.Sat>(native.result).assignment
        assertEquals("0", point.intValue(0))
        assertTrue(point.intValue(1).toLong() > 0)
        assertSame(source, assertNotNull(invocation.preparedPlan).originalSource)
    }

    @Test
    fun `source refutation should finish empty enumeration without constructing a worker`() {
        val open = Bits(1).also { it.set(0) }
        val source = Problem(
            0,
            IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), open, open),
            arrayOf<Factor>(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
                Linear(intArrayOf(-1), intArrayOf(0), LinearOp.LE, -5),
            ),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.ENUMERATE,
                FiniteEngine.MIXED,
            ),
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                finiteRequest = { error("a refuted source constructed a worker") },
            ),
        )

        assertIs<SourceExecutionResult.Refuted>(result)
        assertSame(source, result.invocation.source.originalSource)
        assertEquals(ExecutionOperation.ENUMERATE, result.invocation.operation)
    }

    @Test
    fun `a captured source deadline should retain its native timeout reason`() {
        val source = Problem(
            0, 0, emptyArray(), emptyArray(), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
                cancellation = ExecutionControl.after(Duration.ZERO),
            ),
        )

        val result = assertIs<SourceExecutionResult.Linear>(
            SourceSetup.execute(SourceExecutionRequest(invocation)),
        )

        val native = assertIs<OpenTheoryExecution.Satisfy>(result.result)
        assertEquals(TerminationReason.Timeout, assertIs<OpenTheoryResult.Unknown>(native.result).reason)
        assertSame(source.semantics, result.semantics)
    }

    private val fractionalOpenMps = """
        NAME openint
        ROWS
         N obj
         G r1
         L r2
        COLUMNS
         M1 MARKER INTORG
         x obj 1 r1 3
         x r2 1
         M2 MARKER INTEND
         y obj 1 r1 1
         y r2 -1
        RHS
         rhs r1 1.5
         rhs r2 7
        BOUNDS
         FR bnd x
         FR bnd y
        ENDATA
    """.trimIndent()

    private val theorySources: Map<String, (SemanticOverrides) -> SourceExecutionResult> = mapOf(
        "polynomial" to { overrides ->
            executeFlatZinc("""
                var -10.0..10.0: x;
                var -10.0..10.0: y;
                var -100.0..100.0: p;
                constraint float_times(x, y, p);
                constraint float_lin_eq([1.0], [p], 2.0);
                constraint float_lin_eq([1.0, -1.0], [x, y], 1.0);
                solve satisfy;
            """.trimIndent(), overrides)
        },
        "open reals" to { overrides ->
            executeFlatZinc("""
                var float: x;
                var float: y;
                constraint float_lin_le([1.0, 1.0], [x, y], 10.0);
                constraint float_lin_ne([1.0, -1.0], [x, y], 0.0);
                solve satisfy;
            """.trimIndent(), overrides)
        },
        "open integers" to { overrides -> executeMps(fractionalOpenMps, overrides) },
        "infeasible open integers" to { overrides ->
            executeMps("""
                NAME crossed
                ROWS
                 N obj
                 G r1
                 L r2
                COLUMNS
                 M1 MARKER INTORG
                 x obj 1 r1 1
                 x r2 1
                 y obj 1 r1 1
                 y r2 1
                 M2 MARKER INTEND
                RHS
                 rhs r1 5
                 rhs r2 3
                BOUNDS
                 FR bnd x
                 FR bnd y
                ENDATA
            """.trimIndent(), overrides)
        },
    )

    private fun executeMps(
        source: String,
        overrides: SemanticOverrides,
        theory: TheoryParams = TheoryParams(),
    ): SourceExecutionResult {
        val captured = assertNotNull(Mps.parse(source, overrides).toLinearSourceProblem())
        return SourceSetup.execute(SourceExecutionRequest(SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(captured, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK)),
            theory = theory))
    }

    private fun executeFlatZinc(
        source: String, overrides: SemanticOverrides, nodeBudget: NodeBudget? = null,
    ): SourceExecutionResult {
        val program = parseFlatZinc(source, semanticOverrides = overrides)
        val invocation = program.prepareSourceExecution(SourceSetupRequest(program.sourceAttachment(),
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK))
        return SourceSetup.execute(SourceExecutionRequest(invocation, theory = TheoryParams(nodeBudget = nodeBudget)))
    }

    @Test
    fun `an open linear disequality should have a numerical witness`() {
        val result = assertIs<SourceExecutionResult.Linear>(
            theorySources.getValue("open reals")(SemanticOverrides()),
        )
        val verdict = assertIs<OpenTheoryExecution.Satisfy>(result.result)

        assertIs<OpenTheoryResult.Sat>(verdict.result)
    }

    @Test
    fun `an open reified equality should take the numerical complement`() {
        val source = """
            var float: x;
            var float: y;
            var bool: equal;
            constraint float_lin_eq_reif([1.0, -1.0], [x, y], 0.0, equal);
            constraint bool_eq(equal, false);
            solve satisfy;
        """.trimIndent()
        val result = assertIs<SourceExecutionResult.Linear>(executeFlatZinc(source, SemanticOverrides()))
        val verdict = assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(result.result).result)
        val point = assertIs<OpenTheoryAssignment.Sampled>(verdict.assignment).sample

        val reals = assertNotNull(point.exactReals)
        assertNotEquals(reals[0], reals[1])
    }

    @Test
    fun `an open integer MPS source should optimize with numerical branching`() {
        val result = assertIs<SourceExecutionResult.Linear>(
            theorySources.getValue("open integers")(SemanticOverrides()),
        )

        assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
    }

    @Test
    fun `numerical integer search should retain restrictions from two successive splits`() {
        val source = """
            NAME twice
            ROWS
             N obj
             G a1
             G a2
             G b1
             G b2
            COLUMNS
             M1 MARKER INTORG
             x a1 1 a2 -1
             z b1 1 b2 -1
             M2 MARKER INTEND
             a obj 1 a1 1
             a a2 1
             b obj 1 b1 1
             b b2 1
            RHS
             rhs a1 0.25 a2 -0.25
             rhs b1 0.25 b2 -0.25
            BOUNDS
             FR bnd x
             FR bnd z
             FR bnd a
             FR bnd b
            ENDATA
        """.trimIndent()
        val result = assertIs<SourceExecutionResult.Linear>(executeMps(source, SemanticOverrides()))
        val native = assertIs<OpenTheoryExecution.Optimize>(result.result)
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(native.result)

        assertEquals(BigFraction.ofDouble(0.5), optimum.value)
    }

    @Test
    fun `numerical MPS should preserve the step of an improving open integer ray`() {
        val source = """
            NAME ray
            ROWS
             N obj
             E balance
            COLUMNS
             M1 MARKER INTORG
             x obj -1 balance 1
             M2 MARKER INTEND
             y balance -2
            BOUNDS
             FR bnd x
             FR bnd y
            ENDATA
        """.trimIndent()
        val result = assertIs<SourceExecutionResult.Linear>(executeMps(source, SemanticOverrides()))

        assertEquals(LinearSourceConclusion.UNBOUNDED, result.linearSource?.conclusion)
    }

    @Test
    fun `a crossed open integer MPS source should be numerically infeasible`() {
        val result = assertIs<SourceExecutionResult.Linear>(
            theorySources.getValue("infeasible open integers")(SemanticOverrides()),
        )

        assertEquals(LinearSourceConclusion.UNSATISFIABLE, result.linearSource?.conclusion)
    }

    @Test
    fun `an open integer relaxation needing a split should stay unknown at zero decisions`() {
        val result = assertIs<SourceExecutionResult.Linear>(executeMps(
            fractionalOpenMps, SemanticOverrides(), TheoryParams(maxDecisions = 0)))
        val limit = assertIs<OpenTheoryOptimum.Bounded>(assertIs<OpenTheoryExecution.Optimize>(result.result).result)

        assertEquals(TerminationReason.BudgetExhausted, limit.reason)
    }

    @Test
    fun `numerical open search should retain a one shot cancellation`() {
        var polls = 0
        val result = assertIs<SourceExecutionResult.Linear>(executeMps(
            fractionalOpenMps, SemanticOverrides(), TheoryParams(cancellation = ExecutionControl { ++polls == 1 })))
        val cancelled = assertIs<OpenTheoryOptimum.Bounded>(
            assertIs<OpenTheoryExecution.Optimize>(result.result).result,
        )

        assertEquals(TerminationReason.Cancelled, cancelled.reason)
    }

    @Test
    fun `a numerical product should publish a source checked float witness`() {
        val defaultMode = theorySources.getValue("polynomial")(SemanticOverrides())
        val execution = assertIs<SourceExecutionResult.Polynomial>(defaultMode)

        val result = assertIs<OpenTheoryResult.Sat>(execution.result.result)
        val point = assertIs<OpenTheoryAssignment.Sampled>(result.assignment).sample
        assertNull(point.exactReals)
        assertNull(point.algebraicReals)
    }

    @Test
    fun `a numerical product envelope should refute an incompatible result`() {
        val source = """
            var 1.0..2.0: x; var 1.0..2.0: y; var 0.0..0.0: p;
            constraint float_times(x, y, p);
            solve satisfy;
        """.trimIndent()

        val execution = executeFlatZinc(source, SemanticOverrides())
        assertIs<OpenTheoryResult.Unsat>(assertIs<SourceExecutionResult.Polynomial>(execution).result.result)
    }

    @Test
    fun `a numerical product region should try a point off a disequality boundary`() {
        val source = """
            var 0.0..1.0: x; var 0.0..1.0: u; var 0.0..1.0: v; var float: p;
            constraint float_ne(x, 0.0);
            constraint float_times(u, v, p);
            solve satisfy;
        """.trimIndent()

        val execution = executeFlatZinc(source, SemanticOverrides(), NodeBudget(16))
        val sat = assertIs<OpenTheoryResult.Sat>(assertIs<SourceExecutionResult.Polynomial>(execution).result.result)
        val x = assertIs<OpenTheoryAssignment.Sampled>(sat.assignment).sample.approximateRealValue(0)
        assertTrue(x > 0.0)
    }

    @Test
    fun `a numerical product region should prune an infeasible strict disequality`() {
        val source = """
            var 0.0..0.0: x; var 0.0..1.0: u; var 0.0..1.0: v; var float: p;
            constraint float_ne(x, 0.0);
            constraint float_times(u, v, p);
            solve satisfy;
        """.trimIndent()

        val execution = executeFlatZinc(source, SemanticOverrides(), NodeBudget(16))
        assertIs<OpenTheoryResult.Unsat>(assertIs<SourceExecutionResult.Polynomial>(execution).result.result)
    }

    private val openSquare = """
        var float: x; var 2.0..2.0: p;
        constraint float_times(x, x, p);
        solve satisfy;
    """.trimIndent()

    @Test
    fun `a numerical square should tighten an undeclared range before bisection`() {
        val execution = executeFlatZinc(openSquare, SemanticOverrides(), NodeBudget(128))

        val sat = assertIs<OpenTheoryResult.Sat>(assertIs<SourceExecutionResult.Polynomial>(execution).result.result)
        val x = assertIs<OpenTheoryAssignment.Sampled>(sat.assignment).sample.approximateRealValue(0)
        assertEquals(2.0, x * x, 1e-7)
    }

    @Test
    fun `a numerical product whose operands remain open should stay undecided`() {
        val source = """
            var float: x; var float: y; var 1.0..1.0: p;
            constraint float_times(x, y, p);
            solve satisfy;
        """.trimIndent()

        val execution = executeFlatZinc(source, SemanticOverrides(), NodeBudget(32))
        assertIs<OpenTheoryResult.Unknown>(assertIs<SourceExecutionResult.Polynomial>(execution).result.result)
    }

    @Test
    fun `a numerical square should compose with a representable large integer`() {
        val source = """
            var 9007199254740994..9007199254740994: n;
            var float: t;
            var 1.0..2.0: x; var 2.0..2.0: p;
            constraint int2float(n,t);
            constraint float_times(x,x,p);
            solve satisfy;
        """.trimIndent()

        val execution = executeFlatZinc(source, SemanticOverrides(), NodeBudget(128))

        val sat = assertIs<OpenTheoryResult.Sat>(assertIs<SourceExecutionResult.Polynomial>(execution).result.result)
        val point = assertIs<OpenTheoryAssignment.Sampled>(sat.assignment).sample
        assertEquals(9007199254740994.0, point.approximateRealValue(0))
    }

    @Test
    fun `a numerical square should stop at the spatial node limit`() {
        val execution = executeFlatZinc(openSquare, SemanticOverrides(), NodeBudget(0))

        val routed = assertIs<SourceExecutionResult.Polynomial>(execution)
        val unknown = assertIs<OpenTheoryResult.Unknown>(routed.result.result)
        assertEquals(TerminationReason.BudgetExhausted, unknown.reason)
    }

    @Test
    fun `a zero tolerance should keep the exact theory routes deciding`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

        val verdicts = theorySources.mapValues { (_, execute) ->
            when (val result = execute(exact)) {
                is SourceExecutionResult.Polynomial -> result.result.result::class.simpleName
                is SourceExecutionResult.Linear -> when (val native = result.result) {
                    is OpenTheoryExecution.Satisfy -> native.result::class.simpleName
                    is OpenTheoryExecution.Optimize -> native.result::class.simpleName
                }
                else -> result::class.simpleName
            }
        }

        assertEquals(mapOf("polynomial" to "Sat", "open reals" to "Sat", "open integers" to "Optimal",
            "infeasible open integers" to "Refuted"), verdicts)
    }
}
