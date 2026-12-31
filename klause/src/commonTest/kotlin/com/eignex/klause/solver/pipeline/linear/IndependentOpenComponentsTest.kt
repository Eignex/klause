package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SharedTheoryBudget
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.FactorProjectionProviders
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.independentOpenComponents
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.validation.finite.verifyOpenWitness
import com.eignex.klause.stats.OpenTheoryWorkStats
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.encoder
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import kotlin.time.Duration
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class IndependentOpenComponentsTest {
    private fun independentContradiction() = Problem(1, 3, Array(3) { IntDomain(0, 1) }, listOf(
        Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
        Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.LE, 0),
        Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.GE, 1),
    ), openIntLo = booleanArrayOf(false, false, true), openIntHi = booleanArrayOf(true, false, true))

    // Two integer columns, each declared from zero upwards without an upper bound.
    private fun openPair(vararg rows: Linear) = Problem(
        0, 2, Array(2) { IntDomain(0, 1) }, rows.asList(), openIntHi = booleanArrayOf(true, true),
    )

    private fun openPairAbove(first: Int, second: Int) = openPair(
        Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, first),
        Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, second),
    )

    private fun searchWithoutTheory(
        source: Problem,
        params: TheoryParams = TheoryParams(),
        engine: FiniteEngine = FiniteEngine.BACKTRACK,
    ): OpenTheoryResult = assertIs<OpenTheoryExecution.Satisfy>(
        OpenTheoryPipeline.searchWithoutTheory(OpenTheoryRequest(source).preparedPlan, params, null, engine),
    ).result

    // Composes the independent blocks of a request, each answered by [solve].
    private fun composeBlocks(
        request: OpenTheoryRequest,
        params: TheoryParams,
        solve: (Int, TheoryParams) -> OpenTheoryExecution,
    ): OpenTheoryExecution {
        val layout = request.componentPlan.factorProjections.independentLayout(ExecutionControl.Never)
        val blocks = assertNotNull(layout.selection.projectBlocks(layout.groups, ExecutionControl.Never))
        return composeOpenBlocks(request, layout, params, blocks, null, SourcePublicationObserver(null), solve)
    }

    private fun blockPoint(value: Long) =
        OpenTheoryAssignment.Sampled(Sample(BooleanArray(0), longArrayOf(value)))

    private fun optimalBlock(point: Long, value: Long) = OpenTheoryExecution.Optimize(
        OpenTheoryOptimum.Optimal(blockPoint(point), BigFraction.ofLong(value), SolveStats.EMPTY),
    )

    private fun timedOutBlock(point: Long, value: Long) = OpenTheoryExecution.Optimize(
        OpenTheoryOptimum.Bounded(
            blockPoint(point), BigFraction.ofLong(value), TerminationReason.Timeout, SolveStats.EMPTY,
        ),
    )

    @Test
    fun `strict independent rows retain proof of the unattained infimum`() {
        val source = Problem(0, 0, emptyArray(), Array(2) { id ->
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(id), doubleArrayOf(1.0), LinearOp.GE, 0.0,
                strict = true)
        }, numRealVars = 2, realLower = DoubleArray(2) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(2) { Double.POSITIVE_INFINITY })
        val request = OpenTheoryRequest(source, LinearObjective(realCoefficients = doubleArrayOf(1.0, 1.0)))

        val execution = OpenTheoryPipeline.execute(request)

        val result = assertIs<OpenTheoryOptimum.Bounded>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        val limit = assertIs<SourceClaim.Limit>(assertNotNull(result.linearResult?.terminal).claim)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), limit.value)
    }

    @Test
    fun `a later contradiction overrides an improving ray without publishing its base`() {
        val source = openPair(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            Linear(intArrayOf(2), intArrayOf(1), LinearOp.EQ, 1),
        )
        val request = OpenTheoryRequest(source, LinearObjective(intCoefficients = longArrayOf(-1, 1)))

        val execution = OpenTheoryPipeline.execute(request, onAccepted = { error("partial result") })

        assertIs<OpenTheoryOptimum.Infeasible>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
    }

    @Test
    fun `an open maximum combines independent optima in original coordinates`() {
        val source = openPair(
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 4),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2, 1), constant = 5)
        val request = OpenTheoryRequest(source, objective, maximize = true)
        val published = ArrayList<SourceIncumbentPublication>()

        val execution = OpenTheoryPipeline.execute(
            request, TheoryParams(), FiniteEngine.BACKTRACK, 1, onAccepted = { published.add(it) },
        )

        val result = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals("-23", result.value.toString())
        assertEquals("7", result.assignment.intValue(0))
        assertEquals("4", result.assignment.intValue(1))
        assertEquals(23L, objective.evaluateLong(published.single().sample))
    }

    @Test
    fun `an independent arithmetic contradiction should refute an open CP source`() {
        val source = independentContradiction()
        assertEquals(ProblemPipeline.UNSUPPORTED_OPEN, source.componentPlan().theoryPipeline)

        val invocation = prepareSource(SourceAttachment(source))
        assertIs<SourceProblemRoute.UnsupportedOpen>(invocation.route)

        val result = assertLinear(SourceSetup.execute(SourceExecutionRequest(invocation)))

        assertIs<OpenTheoryResult.Unsat>(assertIs<OpenTheoryExecution.Satisfy>(result).result)
    }

    @Test
    fun `a satisfied independent fragment should leave an unowned component undecided`() {
        val source = Problem(1, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.LE, 0),
        ), openIntHi = booleanArrayOf(true, false, true))

        val unknown = assertIs<OpenTheoryResult.Unknown>(searchWithoutTheory(source))
        assertEquals(TerminationReason.Unsupported, unknown.reason)
    }

    @Test
    fun `satisfaction should join a complete open coordinate with a heuristic component witness`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0), longArrayOf(1), longArrayOf(1), 1),
            Linear(longArrayOf(1), intArrayOf(2), LinearOp.EQ, 1_000_000_000_000),
        ), openIntHi = booleanArrayOf(true, false, true))

        val verdict = searchWithoutTheory(source, TheoryParams(maxFlips = 100, randomSeed = 3), FiniteEngine.MIXED)
        val point = assertIs<OpenTheoryResult.Sat>(verdict, (verdict as? OpenTheoryResult.Unknown)?.reason.toString())
            .assignment
        assertEquals("1000000000000", point.intValue(2))
        assertTrue(point.intValue(0).toLong() >= 0L)
        assertEquals("0", point.intValue(1))
        assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(source, point.toSample(source)))
    }

    @Test
    fun `component projection should preserve declared integer holes`() {
        val source = Problem(0, 3, arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2).excludeValue(1)), listOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.EQ, 1),
        ), openIntHi = booleanArrayOf(true, false, false))

        assertIs<OpenTheoryResult.Unsat>(searchWithoutTheory(source))
    }

    @Test
    fun `projection should retain condition coordinates for unused encoding targets`() {
        val source = Problem(1, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0), longArrayOf(1), longArrayOf(1), 1),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.EQ, 10),
        ), openIntHi = booleanArrayOf(true, false, true))
        val target = EncodingTarget("conditioned-test")
        val selected = FactorProjectionProviders(encodingTargets = setOf(target),
            encoder = EncoderProvider { factor, language ->
                if (language == target && factor is Linear) {
                    Encoder(EncoderSupport.CONDITIONED, listOf(SourceIntId(1)), mapOf(SourceBoolId(0) to true))
                } else BuiltInEncoderProvider.select(factor, language)
            }).prepare(source)

        val component = assertNotNull(selected.independentOpenComponents(ExecutionControl.Never)).single()
        val result = OpenTheoryPipeline.engineFor(component.request).solve(TheoryParams())

        assertIs<OpenTheoryResult.Sat>(result)
        val encoder = component.projection.selection.encoder(0, target)
        assertEquals(listOf(SourceIntId(1)), encoder.requiredIntegers)
        assertEquals(mapOf(SourceBoolId(0) to true), encoder.requiredBooleans)
    }

    @Test
    fun `a shared Boolean should keep arithmetic rows in their unsupported component`() {
        val source = Problem(1, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.LE, 0),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.GE, 1),
        ), openIntLo = booleanArrayOf(false, false, true), openIntHi = booleanArrayOf(true, false, true))

        val components = assertNotNull(FactorProjectionProviders.default().prepare(source)
            .independentOpenComponents(ExecutionControl.Never))

        assertEquals(emptyList(), components)
    }

    @Test
    fun `an independent contradiction should prove infeasibility without an objective cutoff`() {
        val source = independentContradiction()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 0, 1))
        val plan = OpenTheoryRequest(source, objective).preparedPlan

        val result = OpenTheoryPipeline.searchWithoutTheory(plan, TheoryParams(), objective, FiniteEngine.BACKTRACK)

        assertIs<OpenTheoryOptimum.Infeasible>(assertIs<OpenTheoryExecution.Optimize>(result).result)
    }

    @Test
    fun `a stopped independent check should withhold refutation`() {
        val source = independentContradiction()

        val stopped = TheoryParams(cancellation = ExecutionControl { true })
        val unknown = assertIs<OpenTheoryResult.Unknown>(searchWithoutTheory(source, stopped))
        assertEquals(TerminationReason.Cancelled, unknown.reason)
    }

    @Test
    fun `open block composition preserves a complete joined incumbent when timeout expires on the last block`() {
        val source = openPair(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 7),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
        val request = OpenTheoryRequest(source, objective)
        val clock = TestTimeSource()
        val timeout = ExecutionControl.until(clock.markNow() + 1.seconds)
        val params = TheoryParams(timeout = timeout)
        val execution = composeBlocks(request, params) { index, _ ->
            if (index == 0) optimalBlock(point = 0L, value = 0L)
            else {
                clock += 2.seconds
                timedOutBlock(point = 0L, value = 0L)
            }
        }

        val bounded = assertIs<OpenTheoryOptimum.Bounded>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertNotNull(bounded.incumbent)
        assertEquals(BigFraction.ZERO, bounded.value)
        assertEquals(TerminationReason.Timeout, bounded.reason)
    }

    @Test
    fun `finite CP independent block solves through finite solver without spending open theory checks`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = arrayOf(
                IntDomain(0, 1), IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 4),
            ),
            factors = listOf(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 5),
                Cumulative(intArrayOf(1, 2, 3, 4), longArrayOf(1, 1, 1, 1), longArrayOf(1, 1, 1, 1), 1),
                Linear(intArrayOf(2, 2, 2, 2), intArrayOf(1, 2, 3, 4), LinearOp.EQ, 18),
                Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 5),
                Linear(intArrayOf(1, 1), intArrayOf(3, 4), LinearOp.GE, 4),
            ),
            openIntHi = booleanArrayOf(true, false, false, false, false),
        )
        val request = OpenTheoryRequest(
            source,
            componentPlan = source.componentPlan(),
            presolveConfig = PresolveConfig.NONE,
        )

        val execution = OpenTheoryPipeline.execute(
            request,
            TheoryParams(maxLeaves = 4L),
            FiniteEngine.BACKTRACK,
            cores = 1,
        )

        val sat = assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(execution).result)
        assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(source, sat.assignment.toSample(source)))
    }

    @Test
    fun `open block composition splits remaining timeout so an incomplete block leaves time for later blocks`() {
        val source = openPairAbove(2, 3)
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
        val request = OpenTheoryRequest(source, objective)
        val clock = TestTimeSource()
        val params = TheoryParams(timeout = ExecutionControl.until(clock.markNow() + 10.seconds))
        val visited = ArrayList<Int>()

        val execution = composeBlocks(request, params) { index, controls ->
            visited.add(index)
            if (index == 0) {
                while (!controls.timeout()) clock += 1.seconds
                timedOutBlock(point = 4L, value = 4L)
            } else {
                optimalBlock(point = 3L, value = 6L)
            }
        }

        assertEquals(listOf(0, 1), visited)
        val bounded = assertIs<OpenTheoryOptimum.Bounded>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        val sample = assertNotNull(bounded.incumbent).toSample(source)
        assertEquals(4L, sample.intValue(0))
        assertEquals(3L, sample.intValue(1))
        assertEquals(BigFraction.ofLong(10L), bounded.value)
        assertEquals(TerminationReason.Timeout, bounded.reason)
    }

    @Test
    fun `open block composition rolls unused timeout from fast blocks forward to remaining blocks`() {
        val source = openPairAbove(2, 3)
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
        val request = OpenTheoryRequest(source, objective)
        val clock = TestTimeSource()
        val params = TheoryParams(timeout = ExecutionControl.until(clock.markNow() + 10.seconds))

        val execution = composeBlocks(request, params) { index, controls ->
            if (index == 0) {
                clock += 1.seconds
                optimalBlock(point = 2L, value = 2L)
            } else {
                clock += 8.seconds
                assertTrue(!controls.timeout(), "second block should inherit all 9s remaining after fast block 0")
                optimalBlock(point = 3L, value = 6L)
            }
        }

        val optimal = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(BigFraction.ofLong(8L), optimal.value)
    }

    @Test
    fun `a block that used up its share should get the time the other blocks leave`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 1) }, List(3) { id ->
            Linear(intArrayOf(1), intArrayOf(id), LinearOp.GE, 1)
        }, openIntHi = BooleanArray(3) { true })
        val clock = TestTimeSource()
        val params = TheoryParams(timeout = ExecutionControl.until(clock.markNow() + 9.seconds))

        val execution = composeBlocks(OpenTheoryRequest(source), params) { index, controls ->
            var left = if (index == 0) 5 else 0
            while (left > 0 && !controls.timeout()) {
                clock += 1.seconds
                left--
            }
            OpenTheoryExecution.Satisfy(
                if (left == 0) OpenTheoryResult.Sat(blockPoint(1L), SolveStats.EMPTY)
                else OpenTheoryResult.Unknown(TerminationReason.Timeout, SolveStats.EMPTY),
            )
        }

        assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(execution).result)
    }

    // Composes the two blocks of a pair under a presolve ceiling of one second, spending the first block's two
    // seconds partly on presolve, and tells whether presolve may still run in the second block.
    private fun presolvesSecondBlock(presolve: Duration): Boolean {
        val clock = TestTimeSource()
        val stop = ExecutionControl.phaseUntil(clock.markNow() + 1.seconds) or ExecutionControl { false }
        val request = OpenTheoryRequest(openPairAbove(2, 3)).withPresolve(
            PresolveConfig.DEFAULT,
            cancellation = PresolveBudget(1_000L).orSpent(stop).withAccounting(ExecutionControl.Never),
        )
        val stats = SolveStats(presolve = PresolveStats(effort = PresolveConfig.DEFAULT.effortStats(null, presolve)))
        var presolves = false

        composeBlocks(request, TheoryParams()) { index, _ ->
            if (index == 0) clock += 2.seconds else presolves = !request.presolveCancellation()
            OpenTheoryExecution.Satisfy(OpenTheoryResult.Sat(blockPoint(3L), stats))
        }
        return presolves
    }

    @Test
    fun `solving one block should leave the presolve time of the next`() {
        assertTrue(presolvesSecondBlock(presolve = 0.seconds))
    }

    @Test
    fun `the presolve of one block should count against the next`() {
        assertFalse(presolvesSecondBlock(presolve = 2.seconds))
    }

    @Test
    fun `shared block budget avoids zero truncation while debiting spent usage against the ceiling`() {
        val params = TheoryParams(
            maxLeaves = 5L,
            openWorkLimit = 0L,
            maxDecisions = 2L,
            maxFlips = Long.MAX_VALUE,
            alnsIterations = 2,
            maxInstructions = 2L,
            sourceLpWorkLimit = 2L,
            sourceLpAllocationLimit = Long.MAX_VALUE,
            sourceLpOperations = 2,
        )
        val budget = SharedTheoryBudget(params)

        val first = budget.nextShare(100)
        assertEquals(1L, first.maxLeaves)
        assertEquals(0L, first.openWorkLimit)
        assertEquals(1L, first.maxDecisions)
        assertEquals(Long.MAX_VALUE, first.maxFlips)
        assertEquals(1, first.alnsIterations)
        assertEquals(1L, first.maxInstructions)
        assertEquals(1L, first.sourceLpWorkLimit)
        assertEquals(Long.MAX_VALUE, first.sourceLpAllocationLimit)
        assertEquals(1, first.sourceLpOperations)

        budget.debit(first, SolveStats(openTheory = OpenTheoryWorkStats(openBoolDecisions = 1L, openTheoryChecks = 1L)))
        val second = budget.nextShare(99)
        assertEquals(1L, second.maxLeaves)
        assertEquals(1L, second.maxDecisions)
        assertEquals(1, second.alnsIterations)
        assertEquals(1L, second.maxInstructions)
        assertEquals(1L, second.sourceLpWorkLimit)
        assertEquals(1, second.sourceLpOperations)

        budget.debit(second, SolveStats(search = SearchStats(nodes = SumResult(1.0))))
        val third = budget.nextShare(98)
        assertEquals(0L, third.maxDecisions)
        assertEquals(0, third.alnsIterations)
        assertEquals(0L, third.maxInstructions)
        assertEquals(0L, third.sourceLpWorkLimit)
        assertEquals(0, third.sourceLpOperations)
    }

    @Test
    fun `many tiny independent open components batch and solve cleanly under tight finite budgets`() {
        val count = 16
        val source = Problem(
            numBoolVars = 0,
            numIntVars = count,
            intDomains = Array(count) { IntDomain(0, 1) },
            factors = List(count) { i -> Linear(intArrayOf(1), intArrayOf(i), LinearOp.GE, i + 1) },
            openIntHi = BooleanArray(count) { true },
        )
        val request = OpenTheoryRequest(source).withPresolve(PresolveConfig.NONE)

        val execution = OpenTheoryPipeline.execute(
            request,
            TheoryParams(maxLeaves = 8L),
            FiniteEngine.BACKTRACK,
            cores = 1,
        )

        val sat = assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(execution).result)
        val sample = sat.assignment.toSample(source)
        assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(source, sample))
        for (i in 0 until count) assertTrue(sample.intValue(i) >= i + 1L)
    }
}
