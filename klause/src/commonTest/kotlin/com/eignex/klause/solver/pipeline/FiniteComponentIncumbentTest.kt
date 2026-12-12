package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class FiniteComponentIncumbentTest : RuntimeInitializedTest() {
    private val rows = listOf<Factor>(
        Linear(longArrayOf(1, 1, 1), intArrayOf(0, 1, 4), LinearOp.EQ, 7),
        Linear(longArrayOf(1, 1, 1), intArrayOf(2, 3, 4), LinearOp.EQ, 8),
    )
    private val domains = Array(6) { IntDomain(0, 5) }.also {
        it[4] = IntDomain(3, 3)
        it[5] = IntDomain(2, 6)
    }
    private val objective = LinearObjective(intCoefficients = longArrayOf(2, 2, 3, 3, 5, -3), constant = 7L)

    @Test
    fun `joined objective counts shared fixed and isolated columns once`() {
        val trial = trial(rows)

        val point = trial.offer { _, _ -> true }?.sample

        assertEquals(BigFraction.ofLong(27L), objective.evaluateExact(assertNotNull(point)))
    }

    @Test
    fun `a rejected joined point is withheld from the incumbent pool`() {
        val trial = trial(rows)
        var checked = 0

        val point = trial.offer { _, _ ->
            checked++
            false
        }?.sample

        assertEquals(1, checked)
        assertNull(point)
    }

    @Test
    fun `a finite reader joining the blocks prevents a component offer`() {
        val trial = trial(rows + AllDifferent(intArrayOf(0, 2)))

        val point = trial.offer { _, _ -> true }?.sample

        assertNull(point)
    }

    private fun trial(factors: List<Factor>): FiniteComponentIncumbent = FiniteComponentIncumbent(
        Problem.of(0, domains.size, domains, factors).bake(), objective, LpSolveContext.Production,
        PresolveBudget(20_000_000L), NodeBudget(100L), 1L, ExecutionControl.Never,
    )
}
