package com.eignex.klause.lp.engine

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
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
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpEngineTuningTest {
    @Test
    fun `tuned engine factory should preserve scalar fork capability and solve cleanly`() {
        val tuning = LpEngineTuning.DEFAULT.copy(
            defaultRefactorUpdateLimit = 32,
            minCrashPivotRatio = 0.05,
            primalRefreshInterval = 32,
            dualStallThreshold = 4,
            refactorRelativeResidualTolerance = 1e-7,
        )
        val context = LpSolveContext.finite(numerical = false, tuning = tuning)
        val factory = context.tunedEngineFactory
        assertIs<LpScalarForkFactory>(factory)
        assertIs<LpScalarAdoptionFactory>(factory)

        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 2L)
            addVar(0L, 10L, cost = 3L)
            addRow(intArrayOf(0, 1), longArrayOf(1L, 1L), Relation.GE, 4L)
        }.build(Sense.MINIMIZE)

        val certified = solveAndCertify(model, context = context)
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
        assertEquals(BigFraction.ofLong(8L), certified.witness?.objective)
    }

    @Test
    fun `tableau cut extraction should honor overridden max divisor count`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 1L)
            addVar(0L, 10L, cost = 1L)
            addRow(intArrayOf(0, 1), longArrayOf(2L, 2L), Relation.GE, 3L)
        }.build(Sense.MINIMIZE)
        val request = TableauCutRequest(gomoryCuts = 4, mirCuts = 0)

        val defaultCuts = RevisedSimplex(model).use { solver ->
            assertNotNull(solver.solve())
            solver.tableauCuts(request)
        }
        val cappedCuts = RevisedSimplex(
            model,
            tuning = LpEngineTuning.DEFAULT.copy(maxTableauCutDivisors = 0),
        ).use { solver ->
            assertNotNull(solver.solve())
            solver.tableauCuts(request)
        }

        assertTrue(defaultCuts.gomory.isNotEmpty())
        assertTrue(cappedCuts.gomory.isEmpty())
    }

    @Test
    fun `scalar rational reconstruction should honor overridden max terms`() {
        assertNull(reconstructRational(13.0 / 21.0, maxTerms = 1))
        val reconstructed = assertNotNull(reconstructRational(13.0 / 21.0, maxTerms = 20))
        assertEquals(13L, reconstructed.numerator)
        assertEquals(21L, reconstructed.denominator)
    }

    @Test
    fun `integer vector reconstruction should honor overridden max denominator`() {
        assertNull(reconstructIntegerVector(doubleArrayOf(1.0 / 7.0, 2.0 / 7.0), maxDenominator = 5L))
        val vector = assertNotNull(
            reconstructIntegerVector(doubleArrayOf(1.0 / 7.0, 2.0 / 7.0), maxDenominator = 10L),
        )
        assertEquals(listOf(1L, 2L), vector.toList())
    }

    @Test
    fun `exact point witness should honor overridden max point denominator`() {
        val model = LpBuilder().apply {
            addRealVar(0.0, 1.0, cost = 1.0)
            addRealRow(intArrayOf(0), doubleArrayOf(7.0), Relation.EQ, 1.0)
        }.build(Sense.MINIMIZE)
        val primal = doubleArrayOf(1.0 / 7.0)

        assertNull(
            exactPointWitness(
                model,
                primal,
                tuning = LpEngineTuning.DEFAULT.copy(reconstructionMaxDenominator = 5L),
            ),
        )
        val witness = assertNotNull(
            exactPointWitness(
                model,
                primal,
                tuning = LpEngineTuning.DEFAULT.copy(reconstructionMaxDenominator = 10L),
            ),
        )
        assertEquals(BigFraction.of(1L, 7L), witness.primal.single())
    }

    @Test
    fun `derived reconstruction terms and artificial widenings should match defaults and track inputs`() {
        assertEquals(64, LpEngineTuning.DEFAULT.reconstructionMaxTerms)
        assertEquals(2, LpEngineTuning.DEFAULT.maxArtificialWidenings)
        assertEquals(1, LpEngineTuning.DEFAULT.copy(artificialBoundCeiling = 1e12).maxArtificialWidenings)
        assertEquals(0, LpEngineTuning.DEFAULT.copy(artificialBoundCeiling = 1e15).maxArtificialWidenings)
        assertEquals(6, LpEngineTuning.DEFAULT.copy(artificialBoundFactor = 10.0).maxArtificialWidenings)
        assertTrue(LpEngineTuning.DEFAULT.copy(reconstructionMaxDenominator = 1L shl 20).reconstructionMaxTerms < 64)
    }

    @Test
    fun `source execution should apply lp tuning overrides end to end`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 5) },
            Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.GE, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L))
        val options = ExecutionOptions(ExecutionOption.seed(0L)).withTuning(
            listOf(
                "lp.default-refactor-update-limit=100",
                "lp.max-tableau-cut-divisors=32",
                "lp.default-dual-scale-bits=24",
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
