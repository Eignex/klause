package com.eignex.klause.lowering

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class WeightedClauseCoalescingTest {
    @Test
    fun `identical soft clauses in different literal orders should coalesce with summed weight`() {
        val doc = Dimacs.parseWcnf(
            """
            h -1 -2 -3 0
            2 1 -2 1 0
            3 -2 1 -2 0
            4 3 -1 2 0
            6 2 3 -1 0
            """.trimIndent() + "\n",
        )
        val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(KlauseConfig.current.problemSettings()))
        val weighted = assertNotNull(ready.attachment.weightedClauses)
        val relaxation = assertNotNull(
            WeightedClauseRelaxation.prepare(
                weighted.problem.bake(), WeightedClauseObjective(weighted), ExecutionControl.Never,
            ),
        )

        assertEquals(2, weighted.numSoftClauses)
        assertEquals(5, relaxation.problem.numBoolVars)
        assertEquals(
            BigFraction.of(5L, 1L),
            weighted.evaluateCost(Sample(booleanArrayOf(false, true, false), longArrayOf())),
        )
        assertEquals(
            BigFraction.of(10L, 1L),
            weighted.evaluateCost(Sample(booleanArrayOf(true, false, false), longArrayOf())),
        )
        assertEquals(
            BigFraction.ZERO,
            weighted.evaluateCost(Sample(booleanArrayOf(true, true, false), longArrayOf())),
        )
    }

    @Test
    fun `coalescing overflow weights should split into exact chunks without wrapping`() {
        val max = Long.MAX_VALUE
        val doc = Dimacs.parseWcnf(
            """
            h 1 2 0
            $max 1 -2 0
            5 -2 1 0
            7 1 -2 0
            $max 1 2 3 0
            $max 3 1 2 0
            $max 2 3 1 0
            """.trimIndent() + "\n",
        )
        val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(KlauseConfig.current.problemSettings()))
        val weighted = assertNotNull(ready.attachment.weightedClauses)

        assertEquals(5, weighted.numSoftClauses)
        val firstViolated = Sample(booleanArrayOf(false, true, false), longArrayOf())
        assertEquals(BigFraction.of(max, 1L) + BigFraction.of(12L, 1L), weighted.evaluateCost(firstViolated))
        val secondViolated = Sample(booleanArrayOf(false, false, false), longArrayOf())
        assertEquals(
            BigFraction.of(max, 1L) + BigFraction.of(max, 1L) + BigFraction.of(max, 1L),
            weighted.evaluateCost(secondViolated),
        )
        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val cost = assertNotNull(invocation.exactObjectiveValue)(assertNotNull(completed.bestSample))
        assertEquals(BigFraction.ZERO, cost)
    }

    @Test
    fun `coalescing repeated weights into uniform units should fold without guards`() {
        val doc = Dimacs.parseWcnf(
            """
            h 1 2 0
            2 -1 0
            3 -1 0
            5 -2 0
            """.trimIndent() + "\n",
        )
        val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(KlauseConfig.current.problemSettings()))
        val weighted = assertNotNull(ready.attachment.weightedClauses)
        val relaxation = assertNotNull(
            WeightedClauseRelaxation.prepare(
                weighted.problem.bake(), WeightedClauseObjective(weighted), ExecutionControl.Never,
            ),
        )

        assertEquals(2, weighted.numSoftClauses)
        assertEquals(2, relaxation.problem.numBoolVars)
        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE)
        assertEquals(2, invocation.finiteProblem.numBoolVars)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val cost = assertNotNull(invocation.exactObjectiveValue)(assertNotNull(completed.bestSample))
        assertEquals(BigFraction.of(5L, 1L), cost)
    }

    @Test
    fun `coalescing unweighted duplicates into non uniform weights should preserve exact optimum`() {
        val doc = Dimacs.parseWcnf(
            """
            h -1 -2 0
            h -3 0
            1 1 3 0
            1 3 1 0
            1 2 3 0
            """.trimIndent() + "\n",
        )
        for (engine in listOf(FiniteEngine.MIXED, FiniteEngine.FIXED)) {
            val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE, engine)
            val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
            val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
            assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict, "$engine")
            val sample = assertNotNull(completed.bestSample)
            assertEquals(true, sample.boolValue(0), "$engine")
            assertEquals(false, sample.boolValue(1), "$engine")
            assertEquals(false, sample.boolValue(2), "$engine")
            assertEquals(BigFraction.ONE, assertNotNull(invocation.exactObjectiveValue)(sample), "$engine")
        }
    }

    @Test
    fun `direct relaxation preparation on uncoalesced weighted clauses should coalesce before allocating guards`() {
        val hard = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false)))),
        ).bake()
        val uncoalesced = WeightedClauseSource(
            problem = hard,
            numOriginalBoolVars = 3,
            softLiterals = arrayOf(
                intArrayOf(Lit.make(0, true), Lit.make(2, false)),
                intArrayOf(Lit.make(2, false), Lit.make(0, true)),
                intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(0, false)),
                intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(1, true)),
            ),
            softWeights = longArrayOf(2L, 3L, 4L, 5L),
            fixedCost = 1L,
            coalesced = false,
        )
        val objective = WeightedClauseObjective(uncoalesced)
        val relaxation = assertNotNull(WeightedClauseRelaxation.prepare(hard, objective, ExecutionControl.Never))

        assertEquals(5, relaxation.problem.numBoolVars)
        val point = Sample(booleanArrayOf(false, false, true), longArrayOf())
        val extended = assertNotNull(relaxation.extend(point, ExecutionControl.Never))
        assertEquals(objective.evaluateExact(point), relaxation.objective.evaluateExact(extended))
    }

    @Test
    fun `coalesced non uniform unit clauses should retain guarded route through presolve replan`() {
        val doc = Dimacs.parseWcnf(
            """
            p wcnf 4 8 100
            100 3 1 0
            100 4 2 0
            100 -3 -4 1 2 0
            1 -1 0
            1 -2 0
            1 3 0
            1 4 0
            1 4 0
            """.trimIndent() + "\n",
        )
        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val sample = assertNotNull(completed.bestSample)
        assertEquals(BigFraction.ONE, assertNotNull(invocation.exactObjectiveValue)(sample))
    }
}
