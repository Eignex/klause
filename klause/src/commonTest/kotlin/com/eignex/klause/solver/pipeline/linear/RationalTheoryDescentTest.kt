package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.openBounds
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.neighborhood.minimizedSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class RationalTheoryDescentTest {
    // 129 real columns from 0 to 1.
    private val wideBox = realProblem(realLower = DoubleArray(129), realUpper = DoubleArray(129) { 1.0 })
    private val firstColumn = LinearObjective(realCoefficients = DoubleArray(129) { if (it == 0) 1.0 else 0.0 })
    private val declinedAuthority: () -> LpSolveContext = {
        LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })
    }

    private fun RationalTheoryDescent.descend(work: Long = -1, onIncumbent: (MinimizeResult.WithSample) -> Unit = {}) =
        runSlice(ExecutionControl.Never, Long.MAX_VALUE, work, onIncumbent)

    private fun assertWitness(source: Problem, objective: LinearObjective, sample: Sample, value: Double) {
        val candidate = Candidate(sample, value)
        assertIs<Verification.Accepted<*, *>>(openWitnessVerifier(source, objective).verify(candidate))
    }

    @Test
    fun `fallback witness publication should keep the actual bound invocation`() {
        val context = wideBox.minimizedSource(firstColumn)
        val binding = EngineInvocation(
            wideBox.prepareExecutionPlan(firstColumn),
            ModelIdentity.of(wideBox, firstColumn),
            firstColumn,
            scope = context.scope,
        )
        var candidate: MinimizeResult.WithSample? = null

        RationalTheoryDescent(
            wideBox,
            firstColumn,
            TheoryParams(openWorkLimit = 8),
            context,
            publicationInvocation = binding,
        ).use { it.descend { point -> candidate = point } }

        val point = assertNotNull(candidate)
        val publication = assertIs<CompletedEnginePublication.Witness>(
            assertNotNull(point.sample.witnessCertificate).publication,
        )
        assertSame(binding, publication.invocation)
        assertEquals(point.sample, publication.sample)
        assertEquals(point.objective, publication.value)
    }

    @Test
    fun `attained real optimum should require exclusion of strict improvements`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(2.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))

        val result = RationalTheoryDescent(source, objective, TheoryParams()).use { it.descend() }

        assertEquals(-2.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }

    @Test
    fun `retained linear descent should carry a limit outside scalar completion`() {
        val source = realProblem(realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0, strict = true))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val descent = RationalTheoryDescent(source, objective, TheoryParams())

        val result = descent.use { it.descend() }

        assertIs<MinimizeResult.BestFound>(result)
        assertIs<SourceClaim.Limit>(assertNotNull(descent.linearResult?.terminal).claim)
    }

    @Test
    fun `checked declarative witnesses should enter the original source exchange`() {
        val row = ExactSearchRow.of(
            intArrayOf(Term.ofRealVar(0)),
            listOf(BigFraction.ofLong(3)),
            LinearOp.EQ,
            BigFraction.ONE,
        )
        val source = realProblem(row)
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        var accepted = false

        RationalTheoryDescent(source, objective, TheoryParams()).use {
            it.descend { point ->
                val candidate = Candidate(point.sample, point.objective)
                accepted = openWitnessVerifier(source, objective).verify(candidate) is Verification.Accepted
            }
        }

        assertEquals(true, accepted)
    }

    @Test
    fun `closing a paused descent should preserve its typed partial source result`() {
        val source = Problem(
            numBoolVars = 0,
            intBounds = openBounds(),
            factors = arrayOf(
                ExactSearchRow.of(
                    intArrayOf(Term.ofIntVar(0)),
                    listOf(BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ZERO,
                    strict = true,
                ),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val descent = RationalTheoryDescent(source, objective, TheoryParams())

        val paused = descent.descend(work = 1)
        descent.close()

        assertNull(paused)
        val partial = assertNotNull(descent.linearResult)
        assertNull(partial.terminal)
        assertNotNull(partial.incumbent)
        val bound = assertIs<SourceClaim.Bound>(assertNotNull(partial.bound).claim)
        assertEquals(SourceValue.Rational(BigFraction.ZERO), bound.value)
    }

    @Test
    fun `declined numerical authority should keep a checked fallback witness without a terminal`() {
        var candidate: MinimizeResult.WithSample? = null
        val descent = RationalTheoryDescent(wideBox, firstColumn, TheoryParams(openWorkLimit = 8),
            solveContext = declinedAuthority)

        val result = descent.use { it.descend { point -> candidate = point } }

        val witness = assertNotNull(candidate)
        assertEquals(BigFraction.ZERO, firstColumn.evaluateExact(witness.sample))
        assertWitness(wideBox, firstColumn, witness.sample, witness.objective)
        assertIs<MinimizeResult.BestFound>(result)
        val partial = assertNotNull(descent.linearResult)
        assertEquals(BigFraction.ZERO, partial.value)
        assertNull(partial.terminal)
        assertTrue(partial.stats.openTheory.openTheoryChecks >= 2)
    }

    @Test
    fun `declined numerical authority should not renew containing work or checks`() {
        for (params in listOf(TheoryParams(openWorkLimit = 1), TheoryParams(openWorkLimit = 8, maxLeaves = 1))) {
            val result = RationalTheoryDescent(wideBox, firstColumn, params, solveContext = declinedAuthority)
                .use { it.descend() }

            val unknown = assertIs<MinimizeResult.Unknown>(result)
            assertEquals(TerminationReason.BudgetExhausted, unknown.reason)
            assertEquals(1L, unknown.stats.openTheory.openWork)
            assertEquals(1L, unknown.stats.openTheory.openTheoryChecks)
        }
    }

    @Test
    fun `declined numerical authority should not renew a retained slice`() {
        var candidate: MinimizeResult.WithSample? = null
        val descent = RationalTheoryDescent(wideBox, firstColumn, TheoryParams(openWorkLimit = 8),
            solveContext = declinedAuthority)

        descent.use {
            val paused = it.descend(work = 1) { point -> candidate = point }
            assertNull(paused)
            assertNull(candidate)
            assertEquals(1L, it.work)
            it.descend { point -> candidate = point }
        }

        assertNotNull(candidate)
        assertNull(assertNotNull(descent.linearResult).terminal)
    }

    @Test
    fun `declined numerical authority should continue improving an external source witness`() {
        val external = Sample(
            booleanArrayOf(),
            longArrayOf(),
            DoubleArray(129) { 1.0 },
            exactReals = List(129) { BigFraction.ONE },
        )
        val values = ArrayList<BigFraction>()
        val descent = RationalTheoryDescent(wideBox, firstColumn, TheoryParams(openWorkLimit = 8),
            solveContext = declinedAuthority) {
            external to BigFraction.ONE
        }

        descent.use { it.descend { point -> values += firstColumn.evaluateExact(point.sample) } }

        assertEquals(BigFraction.ZERO, values.last())
        assertEquals(BigFraction.ZERO, assertNotNull(descent.linearResult).value)
        assertNull(descent.linearResult?.terminal)
    }

    @Test
    fun `fallback publication failure should retire the retained descent`() {
        val descent = RationalTheoryDescent(wideBox, firstColumn, TheoryParams(openWorkLimit = 8))

        assertFailsWith<IllegalStateException> { descent.descend { error("publication failed") } }

        assertFailsWith<IllegalStateException> { descent.descend() }
        descent.close()
    }

    @Test
    fun `fallback cutoff refutation should withhold original source optimality`() {
        val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        val scoped = wideBox.minimizedSource(firstColumn)
            .restrictedTo(SourceCondition(lower = mapOf(real to BigFraction.ONE)))
        val descent = RationalTheoryDescent(wideBox, firstColumn, TheoryParams(openWorkLimit = 8), scoped,
            solveContext = declinedAuthority)
        val originalWitness = Sample(booleanArrayOf(), longArrayOf(), DoubleArray(129),
            exactReals = List(129) { BigFraction.ZERO })
        assertWitness(wideBox, firstColumn, originalWitness, 0.0)

        val result = descent.use { it.descend() }

        assertEquals(TerminationReason.Unsupported, assertIs<MinimizeResult.BestFound>(result).reason)
        assertEquals(1.0, result.objective)
        val partial = assertNotNull(descent.linearResult)
        assertEquals(scoped.scope, partial.scope)
        assertEquals(BigFraction.ONE, partial.value)
        assertEquals(BigFraction.ONE, assertNotNull(partial.incumbent).exactReals?.get(0))
        assertNull(partial.terminal)
    }

    @Test
    fun `declined numerical authority should find a bounded integer witness within a short descent`() {
        val source = realProblem(
            ExactSearchRow.of(
                intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.ONE),
                LinearOp.GE,
                BigFraction.ofLong(999_999) +
                    BigFraction.ofLong(2).reciprocal(),
            ),
            intDomains = arrayOf(IntDomain(0, 1_000_000)),
            realLower = DoubleArray(129),
            realUpper = DoubleArray(129) { 1.0 },
        )
        var published: MinimizeResult.WithSample? = null

        RationalTheoryDescent(source, firstColumn, TheoryParams(maxDecisions = 4, openWorkLimit = 32))
            .use { it.descend { point -> published = point } }

        val candidate = assertNotNull(published)
        assertWitness(source, firstColumn, candidate.sample, candidate.objective)
    }

    @Test
    fun `exact continuous objective with xor and reified rows should prove unbounded`() {
        val source = realProblem(
            Linear.reified(Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                LinearOp.GE, 0.0),
            Linear.reified(Lit.make(1, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(-1.0, 1.0),
                LinearOp.LE, 0.0),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, false)), targetParity = 0),
            Clause(intArrayOf(Lit.make(2, true))),
            numBoolVars = 3,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 1.0))
        val request = OpenTheoryRequest(source, objective, maximize = true)

        val execution = assertIs<OpenTheoryExecution.Optimize>(
            OpenTheoryPipeline.execute(
                request,
                TheoryParams(maxLeaves = 64, openWorkLimit = 100_000),
                FiniteEngine.FIXED,
            ),
        )

        val unbounded = assertIs<OpenTheoryOptimum.Unbounded>(execution.result)
        assertWitness(source, objective.negated(), unbounded.witness.toSample(source), unbounded.value.toDouble())
    }

    @Test
    fun `exact bounded continuous objective with xor should prove optimal`() {
        val source = realProblem(
            Linear.reified(Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                LinearOp.GE, 2.0),
            Linear.reified(Lit.make(1, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                LinearOp.GE, 5.0),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true)), targetParity = 1),
            numBoolVars = 2,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val request = OpenTheoryRequest(source, objective)

        val execution = assertIs<OpenTheoryExecution.Optimize>(
            OpenTheoryPipeline.execute(
                request,
                TheoryParams(maxLeaves = 64, openWorkLimit = 100_000),
                FiniteEngine.FIXED,
            ),
        )

        val optimal = assertIs<OpenTheoryOptimum.Optimal>(execution.result)
        assertEquals(BigFraction.ofLong(2), optimal.value)
        assertWitness(source, objective, optimal.assignment.toSample(source), optimal.value.toDouble())
    }

    @Test
    fun `exact strict continuous objective with xor should report unattained limit`() {
        val source = realProblem(
            Linear.reified(Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                LinearOp.GE, 1.0, strict = true),
            Linear.reified(Lit.make(1, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                LinearOp.GE, 3.0, strict = true),
            Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true)), targetParity = 1),
            numBoolVars = 2,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val request = OpenTheoryRequest(source, objective)

        val execution = assertIs<OpenTheoryExecution.Optimize>(
            OpenTheoryPipeline.execute(
                request,
                TheoryParams(maxLeaves = 64, openWorkLimit = 100_000),
                FiniteEngine.FIXED,
            ),
        )

        val bounded = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
        assertEquals(BigFraction.ONE, execution.evidence.limitBound)
        val value = assertNotNull(bounded.value)
        assertTrue(value > BigFraction.ONE)
        assertWitness(source, objective, assertNotNull(bounded.incumbent).toSample(source), value.toDouble())
    }
}
