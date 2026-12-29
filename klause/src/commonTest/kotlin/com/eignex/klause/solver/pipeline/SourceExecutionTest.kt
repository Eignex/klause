package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.PooledGuidanceKind
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpExactCapture
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.execution.assertQuadratic
import com.eignex.klause.solver.execution.assertRefuted
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.finite.backtrackRequest
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.afterSourcePreparation
import com.eignex.klause.solver.pipeline.polynomial.prepareSource
import com.eignex.klause.solver.pipeline.polynomial.reconstructSource
import com.eignex.klause.solver.pipeline.polynomial.sourceVerificationReason
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.sourceObjective
import com.eignex.klause.stats.PresolvePreparationStage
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
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.TestTimeSource

class SourceExecutionTest {
    private fun clausesBesideSquare() = Problem(2, 0, emptyArray(), arrayOf(
        Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
        Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
        Product.real(0, 0, 1),
    ), numRealVars = 2, realLower = doubleArrayOf(1.0, 1.0), realUpper = doubleArrayOf(1.0, 1.0))

    private fun fixedSquare() = realProblem(
        Product.real(0, 0, 1),
        realLower = doubleArrayOf(1.0, 1.0),
        realUpper = doubleArrayOf(1.0, 1.0),
    )

    private fun execute(
        request: SourceExecutionRequest,
        callbacks: SourceExecutionCallbacks = SourceExecutionCallbacks(),
    ) = SourceSetup.execute(request, callbacks)

    @Test
    fun `mixed source observations should retain the selected native worker binding`() {
        val source = LinearSourceProblem(listOf(
            sourceVariable("i", true, 0L, 1L),
            sourceVariable("r", false, 0L, 1L),
            sourceVariable("s", false, 0L, 1L),
        ), listOf(LinearSourceRow(List(3) { LinearSourceTerm(it, SemanticRational.ONE) },
            lower = SemanticRational.ONE)),
            LinearSourceObjective(sourceTerms(1 to 1L, 2 to 1L)))
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED)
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

        val result = assertFinite(SourceSetup.execute(request))

        assertEquals(FiniteSolveVerdict.OPTIMAL, assertIs<FiniteSolveOutcome.Completed>(result.outcome).verdict)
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
        val source = clausesBesideSquare()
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
    fun `polynomial source rewrites should reconstruct the original Boolean assignment`() {
        val source = clausesBesideSquare()
        val invocation = prepareSource(SourceAttachment(source))

        val result = execute(SourceExecutionRequest(
            invocation, presolveConfig = PresolveConfig.parse("off,+bve"),
        ))

        val point = assertIs<OpenTheoryResult.Sat>(assertPolynomial(result)).assignment
        assertTrue(point.boolValue(0))
        assertEquals(BigFraction.ONE, assertNotNull(point.algebraicRealValue(0)).rational)
        assertTrue(assertNotNull(result.preparationStats).constraintsRemoved > 0)
    }

    @Test
    fun `polynomial optimization should publish reconstructed source incumbents`() {
        val source = clausesBesideSquare()
        val invocation = prepareSource(
            SourceAttachment(source),
            ExecutionOperation.OPTIMIZE,
            objective = LinearObjective(boolWeights = longArrayOf(0, 1)),
            maximize = true,
        )
        val points = mutableListOf<Sample>()

        val result = assertQuadratic(SourceSetup.execute(SourceExecutionRequest(
            invocation, presolveConfig = PresolveConfig.parse("off,+bve"),
        ), SourceExecutionCallbacks(onQuadraticIncumbent = { points += it.incumbent.sample })))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result)
        assertTrue(optimum.incumbent.sample.boolValue(0))
        assertTrue(optimum.incumbent.sample.boolValue(1))
        assertTrue(points.isNotEmpty())
        assertTrue(points.all { it.boolValue(0) })
    }

    @Test
    fun `reconstructed polynomial witness checking should spend the containing native allowance`() {
        val source = clausesBesideSquare()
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
        val text = "(declare-const x Real) (declare-const y Real) (assert (<= 0.0 x)) (assert (<= 0.0 y)) " +
            "(assert (>= (+ (* $tiny x) (* (* 2.0 $tiny) y)) 0.1))"
        val engines = listOf(
            FiniteEngine.BACKTRACK, FiniteEngine.MIXED, FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS,
        )
        for (engine in engines) {
            val invocation = prepareSource(admitSmt(text).source, engine = engine)

            val result = execute(SourceExecutionRequest(invocation))

            val outcome = assertIs<OpenTheoryResult.Unknown>(result.verdict())
            assertEquals(TerminationReason.RepresentationDeclined, outcome.reason, "$engine")
        }
    }

    @Test
    fun `open source execution should retain an exhausted preparation allowance`() {
        val invocation = prepareSource(admitSmt("(declare-const x Real) (assert (> x 0))").source)
        val budget = PresolveBudget(3).apply { charge(3) }

        val outcome = execute(
            SourceExecutionRequest(invocation, presolveBudget = budget),
        ).verdict()

        assertIs<OpenTheoryResult.Sat>(outcome)
        val effort = assertNotNull(assertNotNull(outcome.stats.presolve).effort)
        assertEquals(3L, effort.work)
        assertEquals(3L, effort.allowance)
        assertEquals(0, effort.rounds)
        assertTrue(effort.passCalls.isEmpty())
    }

    @Test
    fun `finite optimization should retain native interruption after another invocation completes`() {
        val source = Problem(8, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(6, true), Lit.make(7, true))),
        ))
        val attachment = SourceAttachment(source)
        val objective = LinearObjective(boolWeights = longArrayOf(1, 1, 1, 1, 1, 1, 1, 1), constant = 7)
        val stopped = prepareSource(attachment, ExecutionOperation.OPTIMIZE, objective = objective)
        val completed = prepareSource(attachment, ExecutionOperation.OPTIMIZE, objective = objective)

        val interrupted = BacktrackParams(maxDecisions = 5L, nativeSat = false, randomSeed = 0L)
        val first = execute(
            SourceExecutionRequest(stopped, finiteRequest = { backtrackRequest(it, interrupted) }),
        )
        val second = execute(
            SourceExecutionRequest(completed, finiteRequest = { backtrackRequest(it) }),
        )

        val retained = assertIs<MinimizeResult.BestFound>(assertFinite(first).evidence.nativeSourceMinimum)
        assertEquals(TerminationReason.BudgetExhausted, retained.reason)
        val outcome = assertIs<FiniteSolveOutcome.Completed>(assertFinite(first).outcome)
        assertEquals(FiniteSolveVerdict.BEST_FOUND, outcome.verdict)
        assertEquals(retained.sample, outcome.bestSample)
        val finished = assertFinite(second)
        assertIs<MinimizeResult.Optimal>(finished.evidence.nativeSourceMinimum)
        assertEquals(FiniteSolveVerdict.OPTIMAL, assertIs<FiniteSolveOutcome.Completed>(finished.outcome).verdict)
        assertSame(stopped, first.invocation)
        assertSame(completed, second.invocation)
    }

    @Test
    fun `finite dispatch should retain source publication and native outcome`() {
        val source = Problem(0, 1, arrayOf(IntDomain(2, 2)), emptyArray())
        val invocation = prepareSource(SourceAttachment(source), engine = FiniteEngine.MIXED)
        val samples = mutableListOf<Sample>()

        val result = execute(
            SourceExecutionRequest(invocation, finiteRequest = { shape ->
                finiteRequest(shape, FiniteEngine.MIXED, lpConfig = LpConfig.OFF)
            }),
            SourceExecutionCallbacks(finite = FiniteSolveCallbacks(samples::add, { samples += it.sample })),
        )

        val outcome = assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome)
        assertEquals(FiniteSolveVerdict.SAT, outcome.verdict)
        assertEquals(1L, outcome.solutions)
        assertEquals(2L, samples.last().intValue(0))
        assertSame(source.semantics, result.semantics)
        assertSame(invocation, result.invocation)
    }

    @Test
    fun `linear dispatch should retain exact source values and accepted publications`() {
        val source = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0), constant = 7)
        val invocation = prepareSource(SourceAttachment(source), ExecutionOperation.OPTIMIZE, objective = objective)
        val values = mutableListOf<SourceValue>()

        val result = execute(
            SourceExecutionRequest(
                invocation, finiteRequest = { error("an unused finite consumer was constructed") },
            ),
            SourceExecutionCallbacks(onLinearIncumbent = { values += it.value }),
        )

        val native = assertIs<OpenTheoryExecution.Optimize>(assertLinear(result))
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(native.result)
        val expected = BigFraction.ofLong(22) * BigFraction.ofLong(3).reciprocal()
        assertEquals(expected, optimum.value)
        assertEquals(expected, assertIs<SourceValue.Rational>(values.last()).value)
        assertNotNull(native.acceptedIncumbent)
        assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `polynomial dispatch should retain its native completion and resource telemetry`() {
        val source = fixedSquare()
        val invocation = prepareSource(SourceAttachment(source))

        val result = execute(SourceExecutionRequest(invocation))

        val point = assertIs<OpenTheoryResult.Sat>(assertPolynomial(result)).assignment
        assertEquals(BigFraction.ONE, assertNotNull(point.algebraicRealValue(0)).rational)
        assertEquals(BigFraction.ONE, assertNotNull(point.algebraicRealValue(1)).rational)
        assertTrue(assertIs<RouteWork.Polynomial>(result.work).stats.workSpent > 0)
        assertSame(source.semantics, assertPolynomial(result).semantics)
    }

    @Test
    fun `polynomial maximization should retain original objective direction and native optimum`() {
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 1.0), constant = 7)
        val invocation = prepareSource(
            SourceAttachment(fixedSquare()), ExecutionOperation.OPTIMIZE, objective = objective, maximize = true,
        )

        val result = execute(SourceExecutionRequest(invocation))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(assertQuadratic(result).result)
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertEquals(BigFraction.ofLong(8), optimum.incumbent.value.rational)
        assertSame(objective, result.invocation.sourceObjective)
    }

    @Test
    fun `a stopped source invocation should not resume through fresh execution controls`() {
        val source = realProblem(realLower = doubleArrayOf(1.0), realUpper = doubleArrayOf(1.0))
        var stopped = false
        val invocation = prepareSource(SourceAttachment(source), cancellation = ExecutionControl { stopped })
        stopped = true

        val first = execute(SourceExecutionRequest(invocation))
        stopped = false
        val second = execute(SourceExecutionRequest(invocation))

        for (result in listOf(first, second)) {
            assertEquals(TerminationReason.Cancelled, assertIs<OpenTheoryResult.Unknown>(result.verdict()).reason)
            assertSame(source.semantics, result.semantics)
        }
    }

    @Test
    fun `nonfinite enumeration should decline without constructing an execution consumer`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val invocation = prepareSource(SourceAttachment(source), ExecutionOperation.ENUMERATE, FiniteEngine.MIXED)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            finiteRequest = { error("an incompatible finite consumer was constructed") }))

        assertEquals(TerminationReason.Unsupported, assertDeclined(result))
    }

    @Test
    fun `finite dispatch should reject a request bound to another source`() {
        val source = Problem(0, 1, arrayOf(IntDomain(2, 2)), emptyArray())
        val first = prepareSource(SourceAttachment(source), engine = FiniteEngine.FIXED)
        val second = prepareSource(SourceAttachment(source), engine = FiniteEngine.FIXED)

        assertFailsWith<IllegalArgumentException> {
            SourceSetup.execute(
                SourceExecutionRequest(first, finiteRequest = {
                    finiteRequest(second.finiteShape(), lpConfig = LpConfig.OFF)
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
            arrayOf(AllDifferent(intArrayOf(0, 1))),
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
        assertEquals(SourceExecutionKind.HEURISTIC, invocation.executionKind)

        val result = execute(
            SourceExecutionRequest(invocation, theory = TheoryParams(maxFlips = 32, randomSeed = 17)),
        )

        val point = assertIs<OpenTheoryResult.Sat>(result.verdict()).assignment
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
        val invocation = prepareSource(SourceAttachment(source), ExecutionOperation.ENUMERATE, FiniteEngine.MIXED)

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                finiteRequest = { error("a refuted source constructed a worker") },
            ),
        )

        assertRefuted(result)
        assertSame(source, result.invocation.source.originalSource)
        assertEquals(ExecutionOperation.ENUMERATE, result.invocation.operation)
    }

    @Test
    fun `a captured source deadline should retain its native timeout reason`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val invocation = prepareSource(SourceAttachment(source),
            cancellation = ExecutionControl.until(TestTimeSource().markNow()))

        val result = execute(SourceExecutionRequest(invocation))

        assertEquals(TerminationReason.Timeout, assertIs<OpenTheoryResult.Unknown>(result.verdict()).reason)
        assertSame(source.semantics, result.semantics)
    }
}
