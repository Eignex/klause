package com.eignex.klause.presolve

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PresolveInvocationTest {
    private fun applyMatrixOnce(
        pass: PresolvePass,
        lane: PresolveLane,
        problem: BakedProblem,
        context: PresolveContext,
    ): Boolean {
        val control = context.cancellation
        if (control()) return false
        val matrix = when (lane) {
            PresolveLane.SOURCE -> PresolveMatrixCodec.load(
                problem, objective = context.linearObjective, control = control, foldSingleVar = false,
            )
            PresolveLane.FINITE -> PresolveMatrixCodec.loadFinite(
                problem, objective = context.linearObjective, control = control, foldSingleVar = false,
            )
        } ?: return false
        val state = MatrixPassState(
            isFinite = lane == PresolveLane.FINITE,
            passes = listOf(pass),
            finiteBase = problem.takeIf { lane == PresolveLane.FINITE },
        )
        val res = pass.applyMatrix(matrix, state, context, control)
        return res.changed || res.infeasible
    }

    @Test
    fun `row analyses should stop inside a long term scan in either lane`() {
        for (pass in listOf(PresolvePass.MERGE_DUPLICATE_COLUMNS, PresolvePass.REMOVE_REDUNDANT)) {
            for (lane in PresolveLane.entries) {
                var refs = 0
                val linear = Linear(IntArray(256) { 1 }, IntArray(256) { it }, LinearOp.LE, 100)
                val row = object : LinearRow by linear {
                    override fun ref(k: Int): Int {
                        refs++
                        return linear.ref(k)
                    }
                }
                val factor = object : Factor by linear, Propagator by linear.propagatorProjection() {
                    override val structuralKeyWeight: Int get() = 256
                    override val linearForm = LinearForm.Conjunction(listOf(row))
                }
                val problem = BakedProblem(
                    0, 256, Array(256) { IntDomain(0, 2) }, arrayOf(factor), alreadyFolded = true,
                )
                val allowance = 350L
                val budget = PresolveBudget(allowance)
                val context = PresolveContext(cancellation = budget.orSpent(ExecutionControl.Never))
                refs = 0

                val empty = !applyMatrixOnce(pass, lane, problem, context)

                assertTrue(empty, "$pass $lane")
                assertTrue(refs in 1..255, "$pass $lane: $refs term reads")
                assertTrue(budget.spent() in allowance..allowance + 1_024L, "$pass $lane: ${budget.spent()} work")
            }
        }
    }

    @Test
    fun `Boolean cover pins should count as fixed columns in source and both finite hosts`() {
        val pairs = 8
        val problem = Problem(2 * pairs, 0, emptyArray(), List(pairs) { Clause(intArrayOf(4 * it, 4 * it + 2)) })
        val costs = (0 until 2 * pairs).associateWith { if (it % 2 == 0) 2L else 1L }
        for (lane in PresolveLane.entries) {
            for (config in listOf("off,+dual-fix", "off,+dual-fix,+bce")) {
                val budget = PresolveBudget(Long.MAX_VALUE)

                budget.presolveIn(lane, problem, config, PresolveContext(objectiveBoolCoeffs = costs))

                val call = budget.invocations.first { it.pass == "dual-fix" }
                assertEquals(pairs, call.fixedColumns, "$lane $config")
                assertEquals(0, call.narrowedColumns)
                assertEquals(call.input.factors, call.output.factors)
                assertEquals(call.input.occurrences, call.output.occurrences)
            }
        }
    }

    @Test
    fun `interrupted Boolean cover indexing should receive no fixing credit`() {
        val problem = Problem(2, 0, emptyArray(), listOf(Clause(intArrayOf(0, 2))))
        for (lane in PresolveLane.entries) {
            val budget = PresolveBudget(32L)

            budget.presolveIn(
                lane, problem, "off,+dual-fix", PresolveContext(objectiveBoolCoeffs = mapOf(0 to 2L, 1 to 1L)),
            )

            val call = budget.invocations.single()
            assertEquals(PresolveInvocationOutcome.INTERRUPTED, call.outcome)
            assertEquals(0, call.fixedColumns)
            assertEquals(call.input.factors, call.output.factors)
        }
    }

    @Test
    fun `integer comparison folding should remain productive beside real and open columns in either lane`() {
        for (reals in 0..1) {
            val integers = 2 + reals
            val source = Problem(
                2, integers, Array(integers) { IntDomain(0, 3) },
                listOf(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 1),
                    Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(1), LinearOp.GE, 2),
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
                ),
                numRealVars = reals,
                realLower = DoubleArray(reals) { Double.NEGATIVE_INFINITY },
                realUpper = DoubleArray(reals) { Double.POSITIVE_INFINITY },
                openIntHi = BooleanArray(integers) { it == 2 },
            )
            for (lane in PresolveLane.entries) {
                val budget = PresolveBudget(Long.MAX_VALUE)

                val reduced = budget.presolveIn(lane, source, "off,+comparison-clause")

                val invocation = budget.invocations.first()
                assertEquals(PresolveInvocationOutcome.CHANGED, invocation.outcome, "$lane $reals")
                assertTrue(invocation.work > 0L)
                val folded = assertIs<ComparisonClause>(reduced.factors.single())
                assertContentEquals(intArrayOf(0, 1), folded.vars)
                assertContentEquals(arrayOf(LinearOp.LE, LinearOp.LE), folded.ops)
                assertContentEquals(longArrayOf(1, 1), folded.consts)
            }
        }
    }

    @Test
    fun `probing without integer columns should retain constant row refutation`() {
        val problem = boolProblem(0, Linear.exact(intArrayOf(), emptyList(), LinearOp.LE, BigFraction.ONE.negated()))
        val budget = PresolveBudget(Long.MAX_VALUE)

        val result = budget.presolveSource(problem, "off,+probe")

        assertTrue(result.infeasible)
        assertEquals(PresolveInvocationOutcome.REFUTED, budget.invocations.single().outcome)
    }

    @Test
    fun `source subsumption can drop a duplicate beside a long clause under a small allowance`() {
        val longClause = Clause(IntArray(256) { 2 * (it + 2) })
        val clause = Clause(intArrayOf(0, 2))
        val problem = Problem(258, 0, emptyArray(), listOf(longClause, clause, clause))
        val budget = PresolveBudget(4_000L)

        val result = budget.presolveSource(problem, "off,+subsume")

        assertContentEquals(arrayOf(longClause, clause), result.problem.factors)
    }
}
