package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.openBounds
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryEngine
import com.eignex.klause.solver.pipeline.linear.search
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSolveParams
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class OpenTheorySolverHintTest {

    @Test
    fun `proved comparison guards should settle signed equality gates without Boolean decisions`() {
        for (negativeTarget in listOf(false, true)) {
            val target = Lit.make(0, !negativeTarget)
            val model = Problem(
                numBoolVars = 3,
                intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(0, 0), null, null),
                factors = arrayOf<Factor>(
                    Clause(intArrayOf(Lit.negate(target), 2)),
                    Clause(intArrayOf(Lit.negate(target), 4)),
                    Clause(intArrayOf(target, 3, 5)),
                    Linear.reified(Lit.make(1, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
                    Linear.reified(Lit.make(2, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0),
                ),
            )
            val planned = model.componentPlan().search(model, emptyMap())
            try {
                assertIs<ComponentResult.Consistent>(planned.session.initialize())

                val result = planned.session.openRun(3, SearchSolveParams(maxDecisions = 0)).next()

                assertIs<SearchRunEvent.Satisfied>(result)
                assertEquals(!negativeTarget, planned.session.boolValue(0))
                assertEquals(true, planned.session.boolValue(1))
                assertEquals(true, planned.session.boolValue(2))
            } finally {
                planned.close()
            }
        }
    }

    @Test
    fun `ordinary difference splits should keep signed equality semantics without point guidance`() {
        for ((negativeInput, negativeTarget) in listOf(
            false to false,
            false to true,
            true to false,
            true to true,
        )) {
            val target = Lit.make(0, !negativeTarget)
            val left = Lit.make(1, !negativeInput)
            val right = Lit.make(2, true)
            val skeleton = clausedModel(
                3,
                Clause(intArrayOf(Lit.negate(target), left)),
                Clause(intArrayOf(right, Lit.negate(target))),
                Clause(intArrayOf(Lit.negate(right), target, Lit.negate(left))),
            )
            val model = Problem(
                numBoolVars = 3,
                intBounds = skeleton.intBounds,
                factors = arrayOf<Factor>(
                    *skeleton.factors,
                    Linear.reified(Lit.make(1, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
                    Linear.reified(Lit.make(2, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0),
                ),
            )

            val result = OpenTheoryEngine(model, ProblemPipeline.EXACT_LIRA).solve(TheoryParams())

            val sat = assertIs<OpenTheoryResult.Sat>(result)
            assertEquals(false, sat.assignment.boolValue(0))
            assertTrue(satisfiesClauses(model, sat.assignment))
            assertEquals(1L, sat.stats.openHints.noProvider)
            assertEquals(0L, sat.stats.openHints.componentConsultations)
            assertEquals(0L, sat.stats.openHints.componentSelections)
        }
    }

    private fun clausedModel(numBoolVars: Int, vararg clauses: Clause): Problem = Problem(
        numBoolVars = numBoolVars,
        intBounds = openBounds(2),
        factors = arrayOf<Factor>(Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 3), *clauses),
    )

    private fun satisfiesClauses(model: Problem, assignment: OpenTheoryAssignment): Boolean =
        model.factors.filterIsInstance<Clause>().all { clause ->
            clause.literals.any { Lit.evaluate(it, assignment.boolValue(Lit.variable(it))) }
        }
}
