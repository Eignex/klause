package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.bnb.linear.LinearAuthorityInvocation
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.evidence.premise
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.realProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LinearOptimizationExecutionTest {
    private val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
    private val scope = SourceScope(
        SourceRevision("public-linear", "exact-affine"),
        objective = SourceObjective("x", ObjectiveSense.MINIMIZE),
    )
    private val third = BigFraction.of(BIG_ONE, parseBigInt("3"))

    @Test
    fun `cancelling a scoped portfolio should keep its checked incumbent and conditional root bound`() {
        val model = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))
        val request = OpenTheoryRequest(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)))
        val original = assertNotNull(request.linearAuthorityContext(ExecutionControl.Never))
        val context = original.restrictedTo(SourceCondition(lower = mapOf(real to third)))

        for (lanes in listOf(1, 4)) {
            var cancelled = false
            var observed: SourceIncumbentPublication? = null
            val params = TheoryParams(
                openWorkLimit = 100_000,
                maxFlips = 0,
                cancellation = ExecutionControl { cancelled },
            )

            val execution = request.withLinearAuthority(context).optimize(params, FiniteEngine.MIXED, lanes) {
                observed = it
                cancelled = true
            }

            val bounded = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
            val authority = assertNotNull(bounded.linearResult)
            assertEquals(TerminationReason.Cancelled, bounded.reason)
            assertEquals(context.scope, authority.scope)
            assertNull(authority.terminal)
            val bound = assertIs<SourceClaim.Bound>(assertNotNull(authority.bound).claim)
            assertEquals(SourceValue.Rational(third), bound.value)
            assertEquals(
                SourceEvidenceCheck.Checked,
                authority.evidence.verify(bound, context.withLinearAuthority()),
            )
            assertSame(assertNotNull(observed), execution.acceptedIncumbent)
            assertSame(observed.sample, authority.incumbent)
            assertEquals(third, authority.value)
        }
    }

    @Test
    fun `ordinary complete routes should preserve captured exact coordinate pins and source receipts`() {
        val model = realProblem(
            numBoolVars = 1,
            intBounds = nonnegativeInteger(),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val request = OpenTheoryRequest(
            model,
            LinearObjective(intCoefficients = longArrayOf(1), realCoefficients = doubleArrayOf(1.0)),
        )
        val original = assertNotNull(request.linearAuthorityContext(ExecutionControl.Never))
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val wide = BigFraction.ofInteger(parseBigInt("18446744073709551616"))
        val pins = mapOf(integer to wide, real to third)
        val context = original.restrictedTo(SourceCondition(mapOf(0 to true), pins, pins))
        val params = TheoryParams(maxLeaves = 32, openWorkLimit = 100_000, maxFlips = 0)

        for ((engine, lanes) in listOf(FiniteEngine.BACKTRACK to 1, FiniteEngine.MIXED to 4)) {
            val publications = ArrayList<SourceIncumbentPublication>()

            val execution = request.withLinearAuthority(context)
                .optimize(params, engine, lanes) { publications += it }

            val authority = assertNotNull(assertIs<OpenTheoryOptimum.Optimal>(execution.result).linearResult)
            val optimal = assertIs<SourceClaim.Optimal>(assertNotNull(authority.terminal).claim)
            assertEquals(SourceValue.Rational(wide + third), optimal.value)
            assertEquals(
                SourceEvidenceCheck.Checked,
                authority.evidence.verify(optimal, context.withLinearAuthority()),
            )
            val receipt = assertNotNull(execution.acceptedIncumbent)
            assertSame(publications.last(), receipt)
            assertSame(receipt.sample, authority.incumbent)
            assertTrue(receipt.sample.boolValue(0))
            assertEquals(wide.num, receipt.sample.exactIntValue(0))
            assertEquals(third, assertNotNull(receipt.sample.exactReals).single())
        }
    }

    @Test
    fun `ordinary witness only routes should keep exact scoped receipts without terminal claims`() {
        val model = realProblem(
            ExactSearchRow.of(
                intArrayOf(Term.ofRealVar(0)),
                listOf(BigFraction.ONE),
                LinearOp.EQ,
                third,
            ),
        )
        val request = OpenTheoryRequest(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)))
        val original = assertNotNull(request.linearAuthorityContext(ExecutionControl.Never))
        val context = original.restrictedTo(
            SourceCondition(lower = mapOf(real to third), upper = mapOf(real to third)),
        )
        val params = TheoryParams(openWorkLimit = 100_000, maxFlips = 12, alnsIterations = 1)

        for (engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)) {
            val publications = ArrayList<SourceIncumbentPublication>()

            val execution = request.withLinearAuthority(context).optimize(params, engine) { publications += it }

            val bounded = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
            assertNull(bounded.linearResult?.terminal)
            assertNull(bounded.linearResult?.bound)
            val receipt = assertNotNull(execution.acceptedIncumbent)
            assertSame(publications.last(), receipt)
            assertEquals(SourceValue.Rational(third), receipt.value)
            assertEquals(third, assertNotNull(receipt.sample.exactReals).single())
        }
    }

    @Test
    fun `public linear execution should preserve exact wide integer and rational condition pins`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val wide = BigFraction.ofInteger(parseBigInt("18446744073709551616"))
        val pins = mapOf(integer to wide, real to third)
        val context = SourceProofContext(
            scope.copy(condition = SourceCondition(mapOf(0 to true), pins, pins)),
            setOf(bool, integer, real),
            emptyMap(),
            mapOf(integer to BigFraction.ONE, real to BigFraction.ONE),
        )

        val result = OpenTheoryPipeline.optimizeLinear(context)

        val optimal = assertIs<SourceClaim.Optimal>(assertNotNull(result.terminal).claim)
        assertEquals(wide + third, assertIs<SourceValue.Rational>(optimal.value).value)
        assertEquals(wide.num, optimal.sample.exactIntValue(0))
        assertEquals(third, assertNotNull(optimal.sample.exactReals).single())
        assertTrue(optimal.sample.boolValue(0))
        assertEquals(context.scope, result.scope)
    }

    @Test
    fun `a conditional source optimum and bound should not be reused in the parent scope`() {
        val parent = SourceProofContext(scope, setOf(real), emptyMap(), mapOf(real to BigFraction.ONE))
        val restricted = parent.restrictedTo(SourceCondition(lower = mapOf(real to BigFraction.ONE)))
        val result = OpenTheoryPipeline.optimizeLinear(restricted)

        for (evidence in listOf(assertNotNull(result.terminal), assertNotNull(result.bound))) {
            assertIs<SourceEvidenceCheck.Rejected>(
                SourceEvidenceVerifier(parent.withLinearAuthority()).verify(evidence),
            )
        }
    }

    @Test
    fun `sparse source coordinates should decline before witness construction`() {
        val sparse = SourceCoordinate(SourceCoordinate.Kind.Real, 1)
        val context = SourceProofContext(scope, setOf(sparse), emptyMap(), mapOf(sparse to BigFraction.ONE))

        val result = OpenTheoryPipeline.optimizeLinear(context)

        assertEquals(TerminationReason.Unsupported, result.reason)
        assertNull(result.terminal)
    }

    @Test
    fun `public linear execution should keep checkable limit evidence and accepted source values`() {
        val context = SourceProofContext(
            scope,
            setOf(real),
            mapOf("positive" to premise(0L, real to -1L, strict = true)),
            mapOf(real to BigFraction.ONE),
        )
        val accepted = ArrayList<BigFraction>()

        val result = OpenTheoryPipeline.optimizeLinear(context) { _, value -> accepted += value }

        val claim = assertIs<SourceClaim.Limit>(assertNotNull(result.terminal).claim)
        assertEquals(SourceEvidenceCheck.Checked, result.evidence.verify(claim, context.withLinearAuthority()))
        assertEquals(result.value, accepted.last())
    }

    @Test
    fun `callback failure should retire the native invocation before another slice`() {
        val context = SourceProofContext(
            scope, setOf(real), mapOf("lower" to premise(-1L, real to -1L)), mapOf(real to BigFraction.ONE),
        )
        val invocation = LinearAuthorityInvocation(context, TheoryParams())

        assertFailsWith<IllegalArgumentException> {
            invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ ->
                throw IllegalArgumentException("publication failed")
            }
        }

        assertFailsWith<IllegalStateException> {
            invocation.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> }
        }
        invocation.close()
    }

    @Test
    fun `direct exact backtrack execution should complete across a small source lp work quantum`() {
        val x = intArrayOf(Term.ofRealVar(0))
        val three = listOf(BigFraction.ofLong(3))
        val model = realProblem(
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            ExactSearchRow.of(x, three, LinearOp.GE, BigFraction.ONE),
            ExactSearchRow.of(x, three, LinearOp.LE, BigFraction.ofLong(2)),
        )
        val request = OpenTheoryRequest(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)))
        val tuning = EngineTuning(lp = LpTuning.DEFAULT.copy(sourceLpWorkQuantum = 1L))

        val execution = OpenTheoryPipeline.execute(
            request,
            TheoryParams(),
            engine = FiniteEngine.BACKTRACK,
            cores = 1,
            tuning = tuning,
        )

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(third, optimum.value)
    }
}
