package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.pipeline.linear.SearchComponentOpening
import com.eignex.klause.solver.pipeline.linear.theoryComponentFactory
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class TheoryComponentFactoryTest {
    @Test
    fun `component plan should build the selected theory fragment component`() {
        val openUpper = Bits(2).also { it.set(1) }
        val model = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(3, 0), null, openUpper),
            factors = arrayOf(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 4),
            ),
        )

        val component = model.openedTheoryComponent()

        assertIs<ExactLiraSearchComponent>(component)
    }

    @Test
    fun `component plan should retain exact LRA with no integer columns`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 2.0),
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(3.0),
        )

        val component = model.openedTheoryComponent()

        assertIs<ExactLiraSearchComponent>(component)
    }

    private fun Problem.openedTheoryComponent(): SearchComponent {
        val plan = componentPlan()
        val factory = assertNotNull(plan.theoryComponentFactory(plan.composedTheoryFragment(this)) { null })
        return SearchInvocationResources().use { resources ->
            factory(SearchComponentOpening(ExecutionControl.Never, null, null, resources)).single()
        }
    }
}
