package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class BoundedIntegerProbingTest {
    @Test
    fun `a single probe should tighten a small domain before exploring a wide equality`() {
        for (lower in listOf(0L, Long.MIN_VALUE)) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val wide = IntDomain(lower, Long.MAX_VALUE)
            val source = intProblem(
                arrayOf(wide, wide, IntDomain(0, 3), IntDomain(0, 3)),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
                Linear(intArrayOf(1, -1), intArrayOf(2, 3), LinearOp.EQ, 0),
                Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 2),
            ).bake(budget.orSpent(ExecutionControl.Never))

            val result = RootBaker.reseed(
                source, BakeConfig(probeInt = true), source.cancellation,
                PresolveTuning.DEFAULT.copy(integerProbeInitialCredit = 1),
            )

            assertEquals(listOf(1L, 1L), (2..3).map { result.rootIntDomain(it).min }, "lower=$lower")
        }
    }

    private val oddCycle = intProblem(
        Array(3) { IntDomain(0, 1) },
        Table(intArrayOf(0, 1), longArrayOf(0, 1, 1, 0)),
        Table(intArrayOf(1, 2), longArrayOf(0, 1, 1, 0)),
        Table(intArrayOf(2, 0), longArrayOf(0, 1, 1, 0)),
    )

    @Test
    fun `completed root refutation should remain terminal`() {
        val budget = PresolveBudget(Long.MAX_VALUE)
        val source = oddCycle.bake(budget.orSpent(ExecutionControl.Never))

        val result = RootBaker.reseed(source, BakeConfig(probeInt = true))

        assertIs<PropagationResult.Unsat>(result.baked)
        assertEquals(PresolveInvocationOutcome.REFUTED, budget.invocations.single().outcome)
    }

    @Test
    fun `integer probe work slice should scale with effortScale and respect integerProbeWorkLimit`() {
        val model = intProblem(
            Array(2) { IntDomain(0, 2) },
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Table(intArrayOf(0, 1), longArrayOf(0, 0, 0, 1, 0, 2, 1, 0, 1, 2, 2, 0, 2, 1, 2, 2)),
        )
        fun runWith(tuning: PresolveTuning, effortScale: Double = 1.0): List<List<Long>> {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val token = budget.orSpent(ExecutionControl.Never)
            val result = RootBaker.reseed(
                model.bake(token), BakeConfig(probeInt = true, effortScale = effortScale), token, tuning,
            )
            return (0..1).map { v -> (0L..2L).filter { it in result.rootIntDomain(v) } }
        }

        assertEquals(List(2) { listOf(0L, 2L) }, runWith(PresolveTuning.DEFAULT))
        assertEquals(List(2) { listOf(0L, 1L, 2L) }, runWith(PresolveTuning.DEFAULT.copy(integerProbeWorkLimit = 1L)))
    }

    @Test
    fun `probing refutes an unsatisfiable divmod and comparison model without explanation overhead`() {
        val budget = PresolveBudget(Long.MAX_VALUE)
        val source = intProblem(
            arrayOf(IntDomain(2, 5), IntDomain(1, 2), IntDomain(0, 1)),
            DivMod(0, bigIntOf(2), 1, 2),
            ComparisonClause(intArrayOf(0, 1), arrayOf(LinearOp.EQ, LinearOp.EQ), longArrayOf(2, 2)),
            ComparisonClause(intArrayOf(0, 2), arrayOf(LinearOp.NE, LinearOp.EQ), longArrayOf(2, 1)),
            ComparisonClause(intArrayOf(0, 1), arrayOf(LinearOp.NE, LinearOp.NE), longArrayOf(4, 2)),
            ComparisonClause(intArrayOf(0, 2), arrayOf(LinearOp.NE, LinearOp.NE), longArrayOf(5, 1)),
        ).bake(budget.orSpent(ExecutionControl.Never))

        val result = RootBaker.reseed(source, BakeConfig(probeInt = true))

        assertIs<PropagationResult.Unsat>(result.baked)
        assertEquals(PresolveInvocationOutcome.REFUTED, budget.invocations.single().outcome)
    }
}
