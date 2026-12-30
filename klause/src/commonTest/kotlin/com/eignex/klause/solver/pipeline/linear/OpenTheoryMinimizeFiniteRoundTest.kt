package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.finiteCutoffBox
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenBranching
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class OpenTheoryMinimizeFiniteRoundTest {
    private val objective = LinearObjective(intCoefficients = longArrayOf(1, 1), constant = 3)
    private val params = TheoryParams(openBranching = OpenBranching.SourceOrder)
    private val noProbes = LpTuning.DEFAULT.let { it.copy(bounding = it.bounding.copy(obbtMaxVars = 0)) }

    // The false branch is visited first. Neither branch bounds y above until an incumbent exists.
    private fun model(): Problem {
        val missing = Bits(2).also {
            it.set(0)
            it.set(1)
        }
        fun lower(value: Boolean, rhs: Long) =
            Linear.implied(Lit.make(0, value), longArrayOf(1), intArrayOf(0), LinearOp.GE, rhs)
        return Problem(
            1, IntBounds.fromModelBounds(LongArray(2), LongArray(2), null, missing),
            arrayOf(lower(false, 20), lower(true, 7)),
        )
    }

    private fun solver(problem: Problem, budget: PresolveBudget? = null) = OpenTheoryMinimizer(
        problem, objective, solutionSetSensitive = true, presolveBudget = budget, lpTuning = noProbes,
    )

    @Test
    fun `the open pipeline can publish a finite improvement on the original columns`() {
        val source = model().withAppendedFactors(
            listOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.NE, 0)),
        )
        val request = OpenTheoryRequest(source, objective)
        val execution = OpenTheoryPipeline.execute(request, params)
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals("finite-cp", optimum.stats.run.backend)
        assertEquals(BigFraction.ofLong(10), optimum.value)
        assertTrue(optimum.assignment.boolValue(0))
        assertEquals("7", optimum.assignment.intValue(0))
        assertEquals("0", optimum.assignment.intValue(1))
    }

    @Test
    fun `a local incumbent switches the remaining descent to CP with the same decision budget`() {
        val source = model()
        val nodes = NodeBudget(1000)
        val seen = ArrayList<String>()
        val budget = PresolveBudget(10_000_000)
        val descent = solver(source, budget).descent(params.copy(nodeBudget = nodes))
        val result = descent.use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, value -> seen.add(value.toString()) }
        }

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(result)
        assertEquals("finite-cp", optimum.stats.run.backend)
        assertEquals(listOf("23", "10"), seen)
        assertEquals(BigFraction.ofLong(10), optimum.value)
        assertTrue(optimum.assignment.boolValue(0))
        assertEquals("7", optimum.assignment.intValue(0))
        assertEquals("0", optimum.assignment.intValue(1))
        assertFalse(source.intBounds.hasUpper(0))
        assertFalse(source.intBounds.hasUpper(1))
        val work = optimum.stats.openTheory
        assertTrue(work.openIntDecisions > 0)
        assertEquals(work.openBoolDecisions + work.openIntDecisions + work.openTheoryDecisions, nodes.spent)
        val referenceBudget = PresolveBudget(10_000_000)
        OpenTheoryMinimizer(
            source, objective, PresolveConfig.NONE, solutionSetSensitive = true,
            presolveBudget = referenceBudget, lpTuning = noProbes,
        ).minimize(params)
        val attempts = budget.preparationStages.filter { it.stage == PresolvePreparationStage.OPEN_BOUND_TIGHTENING }
        val referenceAttempts = referenceBudget.preparationStages.filter {
            it.stage == PresolvePreparationStage.OPEN_BOUND_TIGHTENING
        }
        assertTrue(attempts.size > referenceAttempts.size)
        assertTrue(attempts.sumOf { it.work } > referenceAttempts.sumOf { it.work })
    }

    @Test
    fun `a paused finite round resumes without repeating the incumbent`() {
        val descent = solver(model()).descent(params)
        val seen = ArrayList<String>()
        var result: OpenTheoryOptimum? = null
        descent.use {
            var slices = 0
            while (result == null && slices++ < 100) {
                result = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { _, value ->
                    seen.add(value.toString())
                }
            }
            assertTrue(slices > 1)
        }
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(result)
        assertEquals("finite-cp", optimum.stats.run.backend)
        assertEquals(BigFraction.ofLong(10), optimum.value)
        assertEquals(listOf("23", "10"), seen)
    }

    @Test
    fun `a decision cap reached at the switch preserves the first solution`() {
        val nodes = NodeBudget(1)
        val result = solver(model()).minimize(params.copy(nodeBudget = nodes))
        val bounded = assertIs<OpenTheoryOptimum.Bounded>(result)
        assertEquals(TerminationReason.BudgetExhausted, bounded.reason)
        assertEquals(BigFraction.ofLong(23), bounded.value)
        assertEquals(1L, nodes.spent)
        assertNotNull(bounded.incumbent)
    }

    @Test
    fun `a cancelled improving search returns its incumbent without a proof`() {
        var cancelled = false
        val stop = ExecutionControl { cancelled }
        val result = solver(model()).descent(params.copy(cancellation = stop)).use {
            it.runSlice(stop, Long.MAX_VALUE, -1) { _, _ -> cancelled = true }
        }
        val bounded = assertIs<OpenTheoryOptimum.Bounded>(result)
        assertEquals(TerminationReason.Cancelled, bounded.reason)
        assertEquals(BigFraction.ofLong(23), bounded.value)
    }

    @Test
    fun `refuting an external cutoff does not claim our own optimum`() {
        val result = solver(model()).descent(params) { bigIntOf(10) }.use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _, _ -> error("no improving value") }
        }
        val bounded = assertIs<OpenTheoryOptimum.Bounded>(result)
        assertEquals(TerminationReason.SearchExhausted, bounded.reason)
        assertNull(bounded.incumbent)
        assertEquals("exact-lira", bounded.stats.run.backend)
    }

    @Test
    fun `a gap cutoff keeps the original bound certificate`() {
        val minimizer = OpenTheoryMinimizer(
            model(), objective, gapTolerance = OptimalityTolerance(SemanticRational.ONE),
        )
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(minimizer.minimize(params))
        assertEquals("exact-lira", optimum.stats.run.backend)
        assertEquals(BigFraction.ofLong(9), optimum.gapBound)
    }

    @Test
    fun `disabled presolve retains theory search and reaches the same optimum`() {
        val source = model()
        val reference = OpenTheoryMinimizer(source, objective, PresolveConfig.NONE).minimize(params)
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(reference)
        assertEquals(BigFraction.ofLong(10), optimum.value)
        assertEquals("exact-lira", optimum.stats.run.backend)
    }

    @Test
    fun `a finite cutoff replaces an invented box and intersects declared holes`() {
        val cutoff = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 19)
        val source = Problem(
            0, 2, arrayOf(IntDomain(0, 1), IntDomain(0, 30).excludeValue(8)),
            arrayOf(cutoff), openIntHi = booleanArrayOf(true, false),
        )

        val finite = assertNotNull(source.finiteCutoffBox(ExecutionControl.Never, noProbes))

        assertEquals(19L, finite.finiteIntDomain(0).max)
        assertFalse(8L in finite.finiteIntDomain(1))
        assertEquals(19L, finite.finiteIntDomain(1).max)
        assertFalse(source.intBounds.hasUpper(0))
    }

    @Test
    fun `an unbounded difference cutoff declines the finite switch`() {
        val source = model().withAppendedFactors(
            listOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 19)),
        )
        assertNull(source.finiteCutoffBox(ExecutionControl.Never, noProbes))
    }

    @Test
    fun `an exhausted presolve allowance declines the finite switch`() {
        val source = model().withAppendedFactors(
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 19)),
        )
        val budget = PresolveBudget(1)
        assertNull(source.finiteCutoffBox(budget.slice(1), noProbes))
        assertEquals(0L, budget.remaining())
    }

    @Test
    fun `a real column keeps a complete arithmetic component`() {
        val source = Problem(
            0, model().intBounds, arrayOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 19)),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
        )
        assertNull(source.finiteCutoffBox(ExecutionControl.Never, noProbes))
    }

    @Test
    fun `a negative objective term can close a lower side and unlock another column`() {
        val openLower = Bits(2).also { it.set(0) }
        val openUpper = Bits(2).also { it.set(1) }
        val bounds = IntBounds.fromModelBounds(LongArray(2), LongArray(2), openLower, openUpper)
        val source = Problem(
            0, bounds, arrayOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4),
                Linear(intArrayOf(-2), intArrayOf(0), LinearOp.LE, 9),
            ),
        )
        val finite = assertNotNull(source.finiteCutoffBox(ExecutionControl.Never, noProbes))
        assertEquals(-4L, finite.intBounds.lower(0))
        assertEquals(8L, finite.intBounds.upper(1))
    }
}
