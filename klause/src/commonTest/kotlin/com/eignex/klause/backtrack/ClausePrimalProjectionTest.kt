package com.eignex.klause.backtrack

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.presolve.PresolveClauseEliminator
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ClausePrimalProjectionTest {
    @Test
    fun `a reduced witness should reconstruct hard clauses and scoped pins`() {
        val source = boolProblem(
            5,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, false))),
        )
        val prepared = assertNotNull(
            ClausePrimalProjection.prepare(
                source,
                Assumptions(bools = mapOf(0 to false, 4 to true)),
                true,
                ExecutionControl.Never,
                PresolveClauseEliminator,
            ) {}.projection,
        )

        val result = BacktrackSolver(prepared.problem).minimize(LinearObjective(), BacktrackParams(randomSeed = 0L))
        val sample = prepared.lift((result as MinimizeResult.WithSample).sample)

        assertTrue(!sample.bools[0])
        assertTrue(sample.bools[4])
        assertTrue(
            source.factors.all { factor ->
                (factor as Clause).literals.any { Lit.evaluate(it, sample.bools[Lit.variable(it)]) }
            },
        )
    }
}
