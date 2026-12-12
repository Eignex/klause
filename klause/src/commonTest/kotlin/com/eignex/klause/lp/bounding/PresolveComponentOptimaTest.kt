package com.eignex.klause.lp.bounding

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class PresolveComponentOptimaTest : RuntimeInitializedTest() {
    private val objective = LinearObjective(intCoefficients = longArrayOf(1, 2, 1, 2, 1, 2))
    private val rows = arrayOf<Factor>(
        Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 3),
        Linear(longArrayOf(1, 1), intArrayOf(2, 3), LinearOp.EQ, 3),
        Linear(longArrayOf(1, 1), intArrayOf(4, 5), LinearOp.EQ, 3),
    )

    @Test
    fun `the optima of independent finite blocks should retain their source coordinates`() {
        val problem = Problem(0, 6, Array(6) { IntDomain(0, 5) }, rows).bake()

        val fixings = integralPresolveOptima(problem, objective, PresolveBudget(1_000_000L).slice(1_000_000L))

        assertEquals(mapOf(0 to 3L, 1 to 0L, 2 to 3L, 3 to 0L, 4 to 3L, 5 to 0L),
            fixings.associate { it.variable to it.value })
    }

    @Test
    fun `an unprojected crossing factor should prevent fixing either block`() {
        val problem = Problem(0, 6, Array(6) { IntDomain(0, 5) }, rows + AllDifferent(intArrayOf(0, 2))).bake()

        val fixings = integralPresolveOptima(problem, objective,
            PresolveBudget(1_000_000L).orSpent(ExecutionControl.Never))

        assertEquals(mapOf(4 to 3L, 5 to 0L), fixings.associate { it.variable to it.value })
    }
}
