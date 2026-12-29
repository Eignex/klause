package com.eignex.klause.presolve

import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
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
import kotlin.test.assertTrue

class WeightedClauseRemapTest {
    @Test
    fun `hard equivalence should reduce soft clauses to a tautology and a priced unit`() {
        val doc = Dimacs.parseWcnf(
            """
            h -1 2 0
            h 1 -2 0
            5 1 -2 0
            2 -1 -2 0
            """.trimIndent() + "\n",
        )
        for (engine in listOf(FiniteEngine.MIXED, FiniteEngine.FIXED, FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)) {
            val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE, engine)
            val options = if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
                ExecutionOptions(ExecutionOption.nodeLimit(200L))
            } else {
                ExecutionOptions()
            }
            val solved = assertFinite(
                SourceSetup.execute(SourceExecutionRequest(invocation, options, randomSeed = 1L)),
            )
            val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
            val sample = assertNotNull(completed.bestSample)
            assertEquals(sample.boolValue(0), sample.boolValue(1), "$engine")
            assertEquals(BigFraction.ZERO, assertNotNull(invocation.exactObjectiveValue)(sample), "$engine")
            if (engine == FiniteEngine.FIXED) {
                val remapped = assertNotNull(solved.preparation.executionPlan?.weightedClauses)
                val baked = assertIs<BakedProblem>(solved.preparation.problem)
                val relaxation = assertNotNull(
                    WeightedClauseRelaxation.prepare(baked, WeightedClauseObjective(remapped), ExecutionControl.Never),
                )
                assertEquals(1, remapped.numSoftClauses)
                assertEquals(0L, remapped.fixedCost)
                assertEquals(baked.numBoolVars, relaxation.problem.numBoolVars)
            }
            if (engine == FiniteEngine.MIXED || engine == FiniteEngine.FIXED) {
                assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict, "$engine")
            }
        }
    }

    @Test
    fun `opposite polarity hard equivalence should remap soft literals and coalesce newly equal clauses`() {
        val doc = Dimacs.parseWcnf(
            """
            h 1 2 0
            h -1 -2 0
            5 1 2 0
            3 1 -2 0
            4 -2 3 0
            6 1 3 0
            2 -3 0
            """.trimIndent() + "\n",
        )
        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val remapped = assertNotNull(solved.preparation.executionPlan?.weightedClauses)
        assertEquals(3, remapped.numSoftClauses)

        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val sample = assertNotNull(completed.bestSample)
        assertTrue(sample.boolValue(0) != sample.boolValue(1))
        assertEquals(BigFraction.ZERO, assertNotNull(invocation.exactObjectiveValue)(sample))
    }

    @Test
    fun `hard unit pins should fold satisfied soft clauses and move falsified clauses to fixed cost`() {
        val doc = Dimacs.parseWcnf(
            """
            h 1 0
            h -1 2 0
            5 -1 -2 0
            7 2 3 0
            4 -2 3 0
            """.trimIndent() + "\n",
        )
        for (engine in listOf(FiniteEngine.MIXED, FiniteEngine.FIXED)) {
            val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE, engine)
            val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
            val remapped = assertNotNull(solved.preparation.executionPlan?.weightedClauses)
            assertEquals(5L, remapped.fixedCost, "$engine")
            assertEquals(1, remapped.numSoftClauses, "$engine")
            val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
            assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict, "$engine")
            val sample = assertNotNull(completed.bestSample)
            assertEquals(true, sample.boolValue(0))
            assertEquals(true, sample.boolValue(1))
            assertEquals(true, sample.boolValue(2))
            assertEquals(BigFraction.of(5L, 1L), assertNotNull(invocation.exactObjectiveValue)(sample))
        }
    }

    @Test
    fun `all soft clauses resolved by hard pins should solve with exact constant cost`() {
        val doc = Dimacs.parseWcnf(
            """
            h 1 0
            h -2 0
            5 -1 2 0
            8 1 3 0
            0 -3 0
            """.trimIndent() + "\n",
        )
        for (engine in listOf(FiniteEngine.MIXED, FiniteEngine.FIXED)) {
            val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE, engine)
            val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
            val remapped = assertNotNull(solved.preparation.executionPlan?.weightedClauses)
            assertEquals(0, remapped.numSoftClauses, "$engine")
            assertEquals(5L, remapped.fixedCost, "$engine")
            val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
            assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict, "$engine")
            val sample = assertNotNull(completed.bestSample)
            assertEquals(true, sample.boolValue(0))
            assertEquals(false, sample.boolValue(1))
            assertEquals(BigFraction.of(5L, 1L), assertNotNull(invocation.exactObjectiveValue)(sample))
        }
    }

    @Test
    fun `falsified soft clause overflowing max long fixed cost should remain exact`() {
        val max = Long.MAX_VALUE
        val doc = Dimacs.parseWcnf(
            """
            $max 0
            h -1 0
            h -2 0
            7 1 2 0
            """.trimIndent() + "\n",
        )
        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val sample = assertNotNull(completed.bestSample)
        assertEquals(false, sample.boolValue(0))
        assertEquals(false, sample.boolValue(1))
        assertEquals(
            BigFraction.of(max, 1L) + BigFraction.of(7L, 1L),
            assertNotNull(invocation.exactObjectiveValue)(sample),
        )
    }

    @Test
    fun `unsatisfiable hard clauses with soft clauses should prove infeasible`() {
        val doc = Dimacs.parseWcnf(
            """
            h 1 2 0
            h -1 2 0
            h 1 -2 0
            h -1 -2 0
            5 1 2 0
            3 -1 -2 0
            """.trimIndent() + "\n",
        )
        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.UNSAT, completed.verdict)
    }

    @Test
    fun `sparse headerless wcnf with hard equivalence should preserve original coordinates and cost`() {
        val doc = Dimacs.parseWcnf(
            """
            h -1 1000000 0
            h 1 -1000000 0
            5 1 -1000000 0
            2 -1 -1000000 0
            """.trimIndent() + "\n",
        )
        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val sample = assertNotNull(completed.bestSample)
        assertEquals(1_000_000, sample.numBoolVars)
        assertEquals(sample.boolValue(0), sample.boolValue(999_999))
        assertEquals(BigFraction.ZERO, assertNotNull(invocation.exactObjectiveValue)(sample))
    }

    @Test
    fun `weighted presolve should forbid hard satisfiability only eliminations even when requested`() {
        val doc = Dimacs.parseWcnf(
            """
            h 1 2 0
            h 1 3 0
            10 -1 4 0
            10 -1 -4 0
            1 -2 0
            1 -3 0
            """.trimIndent() + "\n",
        )
        val aggressive = PresolveConfig.parse("aggressive,+bve,+bce,+symmetry,+dual-fix")
        val invocation = prepareSource(SourceAttachment(doc), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, ExecutionOptions(), presolveConfig = aggressive),
            ),
        )
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val sample = assertNotNull(completed.bestSample)
        assertEquals(false, sample.boolValue(0))
        assertEquals(true, sample.boolValue(1))
        assertEquals(true, sample.boolValue(2))
        assertEquals(BigFraction.of(2L, 1L), assertNotNull(invocation.exactObjectiveValue)(sample))
    }
}
