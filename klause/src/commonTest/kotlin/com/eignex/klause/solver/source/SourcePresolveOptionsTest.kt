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
    fun `effort overrides should stay local to the request`() {
        val params = listOf("presolve-abort-fraction=0.01", "presolve-max-rounds=3", "seed=7")

        val edited = SourceExecutionRequest(
            prepareSource(source, engine = FiniteEngine.BACKTRACK),
            ExecutionOptions.parse(params),
        ).finite().presolveConfig
        val next = PresolveConfig.DEFAULT

        assertEquals(0.01, edited.abortFraction)
        assertEquals(3, edited.maxRounds)
        assertEquals(listOf("presolve-abort-fraction=0.01", "presolve-max-rounds=3", "seed=7"), params)
        assertEquals(0.001, next.abortFraction)
        assertEquals(16, next.maxRounds)
    }

    @Test
    fun `plan adaptations should retain experiment effort`() {
        val base = PresolveConfig(PresolveEmphasis.AGGRESSIVE)
        val params = listOf("presolve-probe-per-var=9", "presolve-probe-total=40", "presolve-max-rounds=2")

        val adapted = SourceExecutionRequest(
            prepareSource(source, engine = FiniteEngine.LOCAL_SEARCH),
            ExecutionOptions.parse(params), presolveConfig = base,
        ).finite().presolveConfig.forLocalSearch()

        assertEquals(9, adapted.probeBudgetPerVar())
        assertEquals(40, adapted.probeTotalBudget())
        assertEquals(2, adapted.maxRounds)
        assertEquals(4096, base.probeBudgetPerVar())
    }
}
