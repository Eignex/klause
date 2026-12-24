package com.eignex.klause.solver.pipeline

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
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class IndependentOpenComponentsTest {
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
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            Linear(intArrayOf(2), intArrayOf(1), LinearOp.EQ, 1),
        ), openIntHi = booleanArrayOf(true, true))
        val request = OpenTheoryRequest(source, LinearObjective(intCoefficients = longArrayOf(-1, 1)))

        val execution = OpenTheoryPipeline.execute(request, TheoryParams()) { error("partial result") }

        assertIs<OpenTheoryOptimum.Infeasible>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
    }

    @Test
    fun `an open maximum combines independent optima in original coordinates`() {
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 4),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7),
        ), openIntHi = booleanArrayOf(true, true))
        val objective = LinearObjective(intCoefficients = longArrayOf(2, 1), constant = 5)
        val request = OpenTheoryRequest(source, objective, maximize = true)
        val published = ArrayList<SourceIncumbentPublication>()

        val execution = OpenTheoryPipeline.execute(request, TheoryParams(), FiniteEngine.BACKTRACK, 1) {
            published.add(it)
        }

        val result = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals("-23", result.value.toString())
        assertEquals("7", result.assignment.intValue(0))
        assertEquals("4", result.assignment.intValue(1))
        assertEquals(23L, objective.evaluateLong(published.single().sample))
    }

    @Test
    fun `an independent arithmetic contradiction should refute an open CP source`() {
        val source = Problem(1, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.LE, 0),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.GE, 1),
        ), openIntLo = booleanArrayOf(false, false, true), openIntHi = booleanArrayOf(true, false, true))
        assertEquals(ProblemPipeline.UNSUPPORTED_OPEN, source.componentPlan().theoryPipeline)

        val invocation = prepareSource(SourceAttachment(source))
        assertIs<SourceProblemRoute.UnsupportedOpen>(invocation.engineRoute)

        val result = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        assertIs<OpenTheoryResult.Unsat>(assertIs<OpenTheoryExecution.Satisfy>(result.result).result)
    }

    @Test
    fun `a satisfied independent fragment should leave an unowned component undecided`() {
        val source = Problem(1, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.LE, 0),
        ), openIntHi = booleanArrayOf(true, false, true))

        val result = OpenTheoryPipeline.searchWithoutTheory(source, TheoryParams(), objective = null,
            engine = FiniteEngine.BACKTRACK)

        val unknown = assertIs<OpenTheoryResult.Unknown>(assertIs<OpenTheoryExecution.Satisfy>(result).result)
        assertEquals(TerminationReason.Unsupported, unknown.reason)
    }

    @Test
    fun `satisfaction should join a complete open coordinate with a heuristic component witness`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0), longArrayOf(1), longArrayOf(1), 1),
            Linear(longArrayOf(1), intArrayOf(2), LinearOp.EQ, 1_000_000_000_000),
        ), openIntHi = booleanArrayOf(true, false, true))

        val result = OpenTheoryPipeline.searchWithoutTheory(source, TheoryParams(maxFlips = 100, randomSeed = 3),
            objective = null, engine = FiniteEngine.MIXED)

        val verdict = assertIs<OpenTheoryExecution.Satisfy>(result).result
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

        val result = OpenTheoryPipeline.searchWithoutTheory(source, TheoryParams(), objective = null,
            engine = FiniteEngine.BACKTRACK)

        assertIs<OpenTheoryResult.Unsat>(assertIs<OpenTheoryExecution.Satisfy>(result).result)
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

        val components = assertNotNull(FactorProjectionProviders.Default.prepare(source)
            .independentOpenComponents(ExecutionControl.Never))

        assertEquals(emptyList(), components)
    }

    @Test
    fun `an independent contradiction should prove infeasibility without an objective cutoff`() {
        val source = Problem(1, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.LE, 0),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.GE, 1),
        ), openIntLo = booleanArrayOf(false, false, true), openIntHi = booleanArrayOf(true, false, true))

        val result = OpenTheoryPipeline.searchWithoutTheory(source, TheoryParams(),
            objective = LinearObjective(intCoefficients = longArrayOf(1, 0, 1)), engine = FiniteEngine.BACKTRACK)

        assertIs<OpenTheoryOptimum.Infeasible>(assertIs<OpenTheoryExecution.Optimize>(result).result)
    }

    @Test
    fun `a stopped independent check should withhold refutation`() {
        val source = Problem(1, 3, Array(3) { IntDomain(0, 1) }, listOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.LE, 0),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.GE, 1),
        ), openIntLo = booleanArrayOf(false, false, true), openIntHi = booleanArrayOf(true, false, true))

        val result = OpenTheoryPipeline.searchWithoutTheory(source,
            TheoryParams(cancellation = ExecutionControl { true }), objective = null, engine = FiniteEngine.BACKTRACK)

        val unknown = assertIs<OpenTheoryResult.Unknown>(assertIs<OpenTheoryExecution.Satisfy>(result).result)
        assertEquals(TerminationReason.Cancelled, unknown.reason)
    }

    @Test
    fun `open block composition preserves a complete joined incumbent when timeout expires on the last block`() {
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 7),
        ), openIntHi = booleanArrayOf(true, true))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
        val request = OpenTheoryRequest(source, objective)
        val clock = TestTimeSource()
        val timeout = ExecutionControl.until(clock.markNow() + 1.seconds)
        val params = TheoryParams(timeout = timeout)
        val layout = request.componentPlan.factorProjections.independentLayout(ExecutionControl.Never)
        val blocks = assertNotNull(layout.selection.projectBlocks(layout.groups, ExecutionControl.Never))
        val publication = SourcePublicationObserver(null)

        val execution = composeOpenBlocks(request, layout, params, blocks, null, publication) { index, _ ->
            val sample = Sample(BooleanArray(0), longArrayOf(0L))
            val witness = OpenTheoryAssignment.Sampled(sample)
            if (index == 0) {
                OpenTheoryExecution.Optimize(OpenTheoryOptimum.Optimal(witness, BigFraction.ZERO, SolveStats.EMPTY))
            } else {
                clock += 2.seconds
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Bounded(witness, BigFraction.ZERO, TerminationReason.Timeout, SolveStats.EMPTY),
                )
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
    fun `open block composition preserves aggregated presolve stats and block signatures`() {
        val source = Problem(
            0,
            2,
            Array(2) { IntDomain(0, 1) },
            listOf(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 3),
            ),
            openIntHi = booleanArrayOf(true, true),
        )
        val request = OpenTheoryRequest(source)
        val layout = request.componentPlan.factorProjections.independentLayout(ExecutionControl.Never)
        val blocks = assertNotNull(layout.selection.projectBlocks(layout.groups, ExecutionControl.Never))

        fun runWithBlock0Signature(block0Signature: String): OpenTheoryResult.Sat {
            val publication = SourcePublicationObserver(null)
            val execution = composeOpenBlocks(request, layout, TheoryParams(), blocks, null, publication) { index, _ ->
                val witness = OpenTheoryAssignment.Sampled(
                    Sample(BooleanArray(0), longArrayOf(if (index == 0) 2L else 3L)),
                )
                val blockPresolve = if (index == 0) {
                    PresolveStats(
                        constraintsRemoved = 2,
                        effort = PresolveConfig.DEFAULT.effortStats(null, 5.milliseconds),
                        modelSignature = block0Signature,
                    )
                } else {
                    PresolveStats(
                        constraintsRemoved = 3,
                        effort = PresolveConfig.DEFAULT.effortStats(null, 7.milliseconds),
                        modelSignature = "sig-block-1",
                    )
                }
                OpenTheoryExecution.Satisfy(OpenTheoryResult.Sat(witness, SolveStats(presolve = blockPresolve)))
            }
            return assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(execution).result)
        }

        val first = runWithBlock0Signature("sig-block-0-a")
        val second = runWithBlock0Signature("sig-block-0-b")
        val witness = first.assignment.toSample(source)
        assertEquals(2L, witness.intValue(0))
        assertEquals(3L, witness.intValue(1))
        val presolve = assertNotNull(first.stats.presolve)
        assertEquals(5, presolve.constraintsRemoved)
        assertEquals(12.milliseconds, assertNotNull(presolve.effort).elapsed)
        assertEquals(2, assertNotNull(presolve.components).blocks)
        assertNotEquals(presolve.modelSignature, assertNotNull(second.stats.presolve).modelSignature)
    }

    @Test
    fun `open block composition splits remaining timeout so an incomplete block leaves time for later blocks`() {
        val source = Problem(
            0,
            2,
            Array(2) { IntDomain(0, 1) },
            listOf(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 3),
            ),
            openIntHi = booleanArrayOf(true, true),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
        val request = OpenTheoryRequest(source, objective)
        val clock = TestTimeSource()
        val params = TheoryParams(timeout = ExecutionControl.until(clock.markNow() + 10.seconds))
        val layout = request.componentPlan.factorProjections.independentLayout(ExecutionControl.Never)
        val blocks = assertNotNull(layout.selection.projectBlocks(layout.groups, ExecutionControl.Never))
        val publication = SourcePublicationObserver(null)
        val visited = ArrayList<Int>()

        val execution = composeOpenBlocks(request, layout, params, blocks, null, publication) { index, controls ->
            visited.add(index)
            if (index == 0) {
                while (!controls.timeout()) clock += 1.seconds
                val witness = OpenTheoryAssignment.Sampled(Sample(BooleanArray(0), longArrayOf(4L)))
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Bounded(
                        witness,
                        BigFraction.ofLong(4L),
                        TerminationReason.Timeout,
                        SolveStats.EMPTY,
                    ),
                )
            } else {
                val witness = OpenTheoryAssignment.Sampled(Sample(BooleanArray(0), longArrayOf(3L)))
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Optimal(witness, BigFraction.ofLong(6L), SolveStats.EMPTY),
                )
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
        val source = Problem(
            0,
            2,
            Array(2) { IntDomain(0, 1) },
            listOf(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 3),
            ),
            openIntHi = booleanArrayOf(true, true),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2))
        val request = OpenTheoryRequest(source, objective)
        val clock = TestTimeSource()
        val params = TheoryParams(timeout = ExecutionControl.until(clock.markNow() + 10.seconds))
        val layout = request.componentPlan.factorProjections.independentLayout(ExecutionControl.Never)
        val blocks = assertNotNull(layout.selection.projectBlocks(layout.groups, ExecutionControl.Never))
        val publication = SourcePublicationObserver(null)

        val execution = composeOpenBlocks(request, layout, params, blocks, null, publication) { index, controls ->
            if (index == 0) {
                clock += 1.seconds
                val witness = OpenTheoryAssignment.Sampled(Sample(BooleanArray(0), longArrayOf(2L)))
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Optimal(witness, BigFraction.ofLong(2L), SolveStats.EMPTY),
                )
            } else {
                clock += 8.seconds
                assertTrue(!controls.timeout(), "second block should inherit all 9s remaining after fast block 0")
                val witness = OpenTheoryAssignment.Sampled(Sample(BooleanArray(0), longArrayOf(3L)))
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Optimal(witness, BigFraction.ofLong(6L), SolveStats.EMPTY),
                )
            }
        }

        val optimal = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(BigFraction.ofLong(8L), optimal.value)
    }
}
