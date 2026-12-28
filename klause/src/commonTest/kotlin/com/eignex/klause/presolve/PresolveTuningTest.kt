package com.eignex.klause.presolve

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.SparseRegular
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.presolve.structural.CompactFactorExpansion
import com.eignex.klause.presolve.structural.ExpansionOutcome
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class PresolveTuningTest {
    @Test
    fun `presolve config should apply tuning and effort overrides and keep them across derived copies`() {
        val tuning = PresolveTuning.DEFAULT.copy(maxPresolveRounds = 6)
        val tuned = PresolveConfig.DEFAULT
            .withEffort(probeBudgetPerVar = 12, probeTotalBudget = 300)
            .withTuning(tuning)

        assertEquals(6, tuned.maxRounds)
        assertEquals(12, tuned.probeBudgetPerVar())
        assertEquals(300, tuned.probeTotalBudget())
        val effort = tuned.withEffort(abortFraction = 0.01)
        assertEquals(6, effort.maxRounds)
        assertEquals(12, effort.probeBudgetPerVar())
        assertEquals(300, effort.probeTotalBudget())
        val localSearch = tuned.forLocalSearch()
        assertEquals(6, localSearch.maxRounds)
        assertEquals(12, localSearch.probeBudgetPerVar())
        assertEquals(300, localSearch.probeTotalBudget())
    }

    @Test
    fun `compact factor expansion should honor compact expansion table cap for conflict tables and sparse regular`() {
        val conflict = ConflictTable(intArrayOf(0, 1), longArrayOf(1, 2), longArrayOf(1, 2))
        val regular = SparseRegular(
            intArrayOf(0, 1), 2, intArrayOf(1, 1, 2), longArrayOf(1, 2, 1), intArrayOf(1, 2, 2), 1, intArrayOf(2),
        )
        val problem = intProblem(arrayOf(IntDomain(1, 2), IntDomain(1, 2)), conflict, regular).bake()

        val capped = assertNotNull(
            PresolveMatrixCodec.loadFinite(
                problem,
                tuning = PresolveTuning.DEFAULT.copy(compactExpansionTableCap = 0L),
            ),
        )
        val cappedScan = PresolveScan(ExecutionControl.Never)
        assertEquals(
            ExpansionOutcome.SKIPPED,
            CompactFactorExpansion.expandOnMatrix(capped, 0, conflict, cappedScan),
        )
        assertEquals(
            ExpansionOutcome.SKIPPED,
            CompactFactorExpansion.expandOnMatrix(capped, 1, regular, cappedScan),
        )

        val expanded = assertNotNull(PresolveMatrixCodec.loadFinite(problem))
        val expandedScan = PresolveScan(ExecutionControl.Never)
        assertEquals(
            ExpansionOutcome.EXPANDED,
            CompactFactorExpansion.expandOnMatrix(expanded, 0, conflict, expandedScan),
        )
        assertEquals(
            ExpansionOutcome.EXPANDED,
            CompactFactorExpansion.expandOnMatrix(expanded, 1, regular, expandedScan),
        )
    }

    @Test
    fun `source execution should accept presolve tuning overrides and solve identically`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 3L))
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
            ),
        )
        val options = ExecutionOptions().withTuning(
            listOf(
                "presolve.max-presolve-rounds=4",
                "presolve.rerun-change-fraction=0.05",
                "presolve.domain-carve-span-cap=16",
                "presolve.compact-expansion-table-cap=1024",
            ),
        )
        val request = SourceExecutionRequest(invocation, options)
        val result = SourceSetup.execute(request)
        val answer = assertIs<SourceAnswer.Optimal>(result.answer)
        val rational = assertIs<SourceValue.Rational>(answer.value)
        assertEquals(BigFraction.ofLong(10L), rational.value)
    }
}
