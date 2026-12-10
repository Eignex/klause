package com.eignex.klause.lp.bounding

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveOutcome
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PresolveComponentProofTest : RuntimeInitializedTest() {
    private val unitRow = { vars: IntArray, op: LinearOp, bound: Long ->
        Linear(LongArray(vars.size) { 1L }, vars, op, bound)
    }
    private val exactUnitRow = { vars: IntArray, op: LinearOp, bound: Long ->
        val refs = IntArray(vars.size) { Term.ofIntVar(vars[it]) }
        ExactLinear.of(refs, List(vars.size) { BigFraction.ONE }, op, BigFraction.of(bigIntOf(bound), bigIntOf(1)))
    }

    // A three-column block whose pairwise sums need at least 4.5 in total under a cap of four, beside independent
    // feasible pairs.
    private fun coverSystem(row: (IntArray, LinearOp, Long) -> Factor = unitRow): Problem {
        val independentRows = 24
        val columns = 3 + 2 * (independentRows + 1)
        val cover = arrayOf(
            row(intArrayOf(0, 1), LinearOp.GE, 3),
            row(intArrayOf(1, 2), LinearOp.GE, 3),
            row(intArrayOf(0, 2), LinearOp.GE, 3),
            row(intArrayOf(0, 1, 2), LinearOp.LE, 4),
        )
        val unrelated = Array(2 * independentRows) { index ->
            val column = 3 + index + index / independentRows
            row(intArrayOf(column, column + 1), LinearOp.GE, 3)
        }
        return Problem(0, columns, Array(columns) { IntDomain(0, 10) }, cover + unrelated)
    }

    private fun refuteInPresolve(
        source: Problem,
        budget: PresolveBudget,
        numericalLp: Boolean = false,
    ): PresolveOutcome {
        val objective = LinearObjective(intCoefficients = LongArray(source.numIntVars) { 1L })
        val config = PresolveConfig.parse("off,+probe-int-bounds,+lp-harvest")
        val prepared = PresolvePipeline.prepareSource(source, config, objective, presolveBudget = budget,
            finiteLane = true)
        return PresolvePipeline.run(
            prepared, objective, config, solutionSetSensitive = false, numericalLp = numericalLp,
        )
    }

    @Test
    fun `a refuting component should stop presolve before integer bound probing`() {
        for ((kind, row) in listOf("integer" to unitRow, "exact" to exactUnitRow)) {
            val budget = PresolveBudget(64_000_000)

            val result = refuteInPresolve(coverSystem(row), budget)

            assertTrue(result.stats.infeasible, kind)
            val phase = result.stats.lpStats.phases["PRESOLVE_COMPONENT_PROOF_ROOT"]
            assertEquals(1L, phase?.outcomes?.get("REFUTED"), kind)
            assertTrue(budget.invocations.none { it.pass == PresolvePass.PROBE_INT_BOUNDS.id }, kind)
        }
    }

    @Test
    fun `a component refutation should be reported apart from the LP harvest`() {
        val result = refuteInPresolve(coverSystem(), PresolveBudget(64_000_000))

        assertTrue(result.stats.componentProofRefuted)
        assertEquals(listOf("presolve-component-proof"), result.stats.passes)
        assertNull(result.stats.lpHarvest)
    }

    @Test
    fun `numerical presolve should skip exact component proof in a zero tolerance working model`() {
        val result = refuteInPresolve(coverSystem(exactUnitRow), PresolveBudget(64_000_000), numericalLp = true)

        assertNull(result.stats.lpStats.phases["PRESOLVE_COMPONENT_PROOF_ROOT"])
    }

    @Test
    fun `a component query should decline unaffordable parent assembly after screening`() {
        val problem = coverSystem().bake()
        val stats = LpStatsSink(LpRoute.ROOT)
        val budget = PresolveBudget(1_500L)
        val pricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT

        presolveComponentProof(problem, budget.orSpent(ExecutionControl.Never), pricing, null, stats)

        val phase = stats.snapshot().phases.getValue("PRESOLVE_COMPONENT_PROOF_ROOT")
        assertEquals(1L, phase.outcomes["SOURCE_DECLINED"])
        assertEquals(0L, phase.steps)
        assertTrue(budget.remaining() > 0L)
    }

    @Test
    fun `component proof admission should count both emitted sides of a range`() {
        val columns = 24
        val oneSided = Array<Factor>(2 * columns) { index ->
            val variable = intArrayOf(index % columns)
            if (index < columns) unitRow(variable, LinearOp.GE, 0)
            else unitRow(variable, LinearOp.LE, 10)
        }
        val ranged = Array<Factor>(3) { variable ->
            ExactLinearInterval.of(
                intArrayOf(Term.ofIntVar(variable)), listOf(BigFraction.ONE),
                BigFraction.ofLong(2L), BigFraction.ofLong(8L),
            )
        }
        val problem = Problem(0, columns, Array(columns) { IntDomain(0, 10) }, oneSided + ranged).bake()

        assertTrue(problem.admitsPresolveComponentProof())
    }

    @Test
    fun `component proof admission should decline a positive source feasibility tolerance`() {
        val tolerance = SourceTolerance(absolute = SemanticRational.of(bigIntOf(1), bigIntOf(10)))
        val policies = listOf(
            SourceSemantics(SourceFormat.MPS, feasibilityTolerance = tolerance),
            SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous, feasibilityTolerance = tolerance),
        )

        for (policy in policies) {
            val problem = coverSystem().withSourceSemantics(policy.resolve()).bake()
            assertFalse(problem.admitsPresolveComponentProof(), policy.format.toString())
        }
    }
}
