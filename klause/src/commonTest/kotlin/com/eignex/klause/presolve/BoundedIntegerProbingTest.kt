package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertSame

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

            val result = RootBaker.reseedBounded(source, BakeConfig(probeTotalBudget = 1))

            assertEquals(listOf(1L, 1L), (2..3).map { result.rootIntDomain(it).min }, "lower=$lower")
        }
    }

    @Test
    fun `unfunded probe startup should retain the baked root without rebuild work`() {
        val budget = PresolveBudget(10_000)
        val source = Problem(
            0, 1, arrayOf(IntDomain(0, 3)),
            listOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1)),
        ).bake(budget.orSpent(ExecutionControl.Never))
        budget.charge(budget.remaining() - 400L)

        val result = RootBaker.reseedBounded(source, BakeConfig())

        assertSame(source, result)
        assertEquals(1L, result.rootIntDomain(0).max)
        assertEquals(0L, budget.probeCalls)
        val invocation = budget.invocations.single()
        assertEquals(PresolveInvocationOutcome.INTERRUPTED, invocation.outcome)
        assertEquals(0L, invocation.rebuildWork)
    }

    @Test
    fun `unproductive sparse probing should retain the original model`() {
        val budget = PresolveBudget(Long.MAX_VALUE)
        val source = Problem(
            0, 1, arrayOf(intDomainFromSurvivors(longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE))), emptyList(),
        ).bake(budget.orSpent(ExecutionControl.Never))

        val result = RootBaker.reseedBounded(source, BakeConfig())

        assertSame(source, result)
    }

    private val oddCycle = intProblem(
        Array(3) { IntDomain(0, 1) },
        Table(intArrayOf(0, 1), longArrayOf(0, 1, 1, 0)),
        Table(intArrayOf(1, 2), longArrayOf(0, 1, 1, 0)),
        Table(intArrayOf(2, 0), longArrayOf(0, 1, 1, 0)),
    )

    @Test
    fun `unmetered preparation should leave the optional pilot unfunded`() {
        val source = oddCycle.bake()

        val result = RootBaker.reseedBounded(source, BakeConfig())

        assertSame(source, result)
    }

    @Test
    fun `completed root refutation should remain terminal`() {
        val budget = PresolveBudget(Long.MAX_VALUE)
        val source = oddCycle.bake(budget.orSpent(ExecutionControl.Never))

        val result = RootBaker.reseedBounded(source, BakeConfig())

        assertIs<PropagationResult.Unsat>(result.baked)
        assertEquals(PresolveInvocationOutcome.REFUTED, budget.invocations.single().outcome)
    }

    @Test
    fun `unproductive probing should stop without publishing hypothetical pins`() {
        val budget = PresolveBudget(Long.MAX_VALUE)
        val source = Problem(0, 100, Array(100) { IntDomain(0, 3) }, emptyList())
            .bake(budget.orSpent(ExecutionControl.Never))

        val result = RootBaker.reseedBounded(source, BakeConfig())

        assertEquals(source, result)
        assertEquals(PresolveInvocationOutcome.INTERRUPTED, budget.invocations.single().outcome)
    }

    @Test
    fun `a completed failed probe should retain its exclusion at the probe cap`() {
        for (cap in listOf(1, 2)) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val source = intProblem(
                Array(2) { IntDomain(0, 3) },
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            ).bake(budget.orSpent(ExecutionControl.Never))

            val result = RootBaker.reseedBounded(source, BakeConfig(probeTotalBudget = cap))

            val invocation = budget.invocations.single()
            assertEquals(cap, invocation.narrowedColumns)
            assertEquals(2, (0..1).count { result.rootIntDomain(it).min >= 1L })
            assertEquals(cap.toLong(), budget.probeCalls)
            assertEquals(PresolveInvocationOutcome.INTERRUPTED, invocation.outcome)
        }
    }

    @Test
    fun `integer probe work slice should scale with presolve budget instead of a fixed work ceiling`() {
        val budget = PresolveBudget(8_000_000L)
        budget.tuning = PresolveTuning.DEFAULT.copy(integerProbeBudgetDivisor = 2L)
        val source = intProblem(
            Array(2) { IntDomain(0, 2) },
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Table(intArrayOf(0, 1), longArrayOf(0, 0, 0, 1, 0, 2, 1, 0, 1, 2, 2, 0, 2, 1, 2, 2)),
        ).bake(budget.orSpent(ExecutionControl.Never))

        val result = RootBaker.reseedBounded(source, BakeConfig())

        assertEquals(List(2) { listOf(0L, 2L) }, (0..1).map { v ->
            (0L..2L).filter { it in result.rootIntDomain(v) }
        })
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

        val result = RootBaker.reseedBounded(source, BakeConfig())

        assertIs<PropagationResult.Unsat>(result.baked)
        assertEquals(PresolveInvocationOutcome.REFUTED, budget.invocations.single().outcome)
    }
}
