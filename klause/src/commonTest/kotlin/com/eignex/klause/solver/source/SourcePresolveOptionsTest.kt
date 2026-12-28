package com.eignex.klause.solver.source

import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveEmphasis
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.finite.finite
import com.eignex.klause.solver.plan.FiniteEngine
import kotlin.test.Test
import kotlin.test.assertEquals

class SourcePresolveOptionsTest {
    private val source = SourceAttachment(Problem(0, 0, emptyArray(), emptyArray()))

    @Test
    fun `plan adaptations should retain experiment effort`() {
        val base = PresolveConfig(PresolveEmphasis.AGGRESSIVE)
        val tuning = listOf(
            "presolve.probe-per-var=9",
            "presolve.probe-total=40",
            "presolve.max-presolve-rounds=2",
        )

        val adapted = SourceExecutionRequest(
            prepareSource(source, engine = FiniteEngine.LOCAL_SEARCH),
            ExecutionOptions().withTuning(tuning), presolveConfig = base,
        ).finite().presolveConfig.forLocalSearch()

        assertEquals(9, adapted.probeBudgetPerVar())
        assertEquals(40, adapted.probeTotalBudget())
        assertEquals(2, adapted.maxRounds)
        assertEquals(4096, base.probeBudgetPerVar())
    }
}
