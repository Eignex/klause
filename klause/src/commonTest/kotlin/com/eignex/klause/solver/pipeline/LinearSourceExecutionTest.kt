package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.LinearSourceOutcome
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LinearSourceExecutionTest {
    @Test
    fun `assumptions should withhold the source optimum of a polynomial run`() {
        val source = Mps.parse(
            """
            NAME QP
            ROWS
             N OBJ
            COLUMNS
             M0 'MARKER' 'INTORG'
             X OBJ -4
             M1 'MARKER' 'INTEND'
            BOUNDS
             UP B X 4
            QUADOBJ
             X X 2
            ENDATA
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        assertIs<SourceProblemRoute.Polynomial>(invocation.route)

        val whole = invocation.solveUnder(Assumptions.None)
        val pinned = invocation.solveUnder(Assumptions.None.withInt(0, 1L))

        assertEquals(LinearSourceConclusion.OPTIMAL, whole.conclusion)
        assertEquals(LinearSourceConclusion.OPTIMAL, pinned.nativeConclusion)
        assertEquals(LinearSourceConclusion.SATISFIABLE, pinned.conclusion)
    }

    private fun PreparedSourceInvocation.solveUnder(assumptions: Assumptions): LinearSourceOutcome {
        val polynomial = PolynomialTheoryParams(
            maximumWork = 100_000, strategy = PolynomialStrategyParams(assumptions = assumptions),
        )
        return assertNotNull(SourceSetup.execute(SourceExecutionRequest(this, polynomial = polynomial)).linearSource)
    }

    @Test
    fun `finite companions should retain finite source completion when numerical funding is disabled`() {
        val source = halfCover(LinearSourceObjective(sourceTerms(0 to 1L)))
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED)
        assertIs<SourceProblemRoute.Finite>(invocation.route)

        val result = invocation.solveUnpresolved(ExecutionOptions(ExecutionOption.sourceLpWorkLimit(0)))

        assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
        assertEquals(BigFraction.ZERO, result.linearSource?.incumbent?.objective)
        assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome)
    }

    @Test
    fun `linear source finite companions should consume checked numerical completion`() {
        for (sense in ObjectiveSense.entries) {
            val source = halfCover(LinearSourceObjective(sourceTerms(0 to 1L, 1 to 1L), sense = sense))
            val invocation = prepareSource(
                source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, maximize = sense == ObjectiveSense.MAXIMIZE,
            )

            val result = invocation.solveUnpresolved()

            assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
            val expected = if (sense == ObjectiveSense.MAXIMIZE) BigFraction.ofLong(2)
            else BigFraction.of(BIG_ONE, bigIntOf(2))
            assertEquals(expected, result.linearSource?.incumbent?.objective)
            val completed = assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome)
            assertNotNull(completed.stats.smt.completeSearchStages?.get("finiteNumericalCompanionOptimal"))
        }
    }

    @Test
    fun `an integral real backing should reconstruct an optimized original source point`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("z", false), sourceVariable("x", true, 0L, 1L)),
            listOf(sourceRow(0 to 1L, 1 to -3L, lower = 2L, upper = 2L)),
            LinearSourceObjective(sourceTerms(0 to 1L), sense = ObjectiveSense.MAXIMIZE),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, maximize = true)

        val result = invocation.solveFinite {
            finiteRequest(it, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig(), nodeBudget = NodeBudget(100))
        }

        val finite = assertFinite(result)
        val completed = assertIs<FiniteSolveOutcome.Completed>(finite.outcome)
        val outcome = assertNotNull(result.linearSource)
        val diagnostic = "native=${outcome.nativeConclusion}, source=${outcome.conclusion}, " +
            "nominal=${outcome.nominalSourceExact}, " +
            "unrestricted=${outcome.nativeClaimsUnrestricted}, exact=${outcome.incumbent?.exact}, " +
            "values=${outcome.incumbent?.values}, objective=${outcome.incumbent?.objective}, " +
            "arms=${completed.stats.portfolio.arms}"
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict, diagnostic)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion, diagnostic)
        assertEquals(listOf(BigFraction.ofLong(5), BigFraction.ONE), outcome.incumbent?.values)
        assertEquals(BigFraction.ofLong(5), outcome.incumbent?.objective)
    }

    @Test
    fun `an extra exact source filter should remain separate from optimum permission`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(sourceRow(0 to 10L, lower = 1L)),
            LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
        var checked = 0

        val result = invocation.solveFinite { shape ->
            finiteRequest(
                shape,
                toleranceCheck = {
                    checked++
                    true
                },
            )
        }

        val outcome = assertNotNull(result.linearSource)
        assertTrue(checked > 0)
        assertFalse(outcome.nativeClaimsUnrestricted)
        assertEquals(BigFraction.ofLong(10).reciprocal(), outcome.incumbent?.objective)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.nativeConclusion)
        assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
    }

    @Test
    fun `a rebuilt witness should retain typed exact reals and recovered source integers`() {
        val source = LinearSourceProblem(
            listOf(
                sourceVariable("n", true, 3L, 3L),
                LinearSourceVariable("x", false),
            ),
            listOf(
                sourceRow(1 to 3L, lower = 1L, upper = 1L)
            ),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)
        val exact = BigFraction.ofLong(3).reciprocal()
        val sample = Sample(
            booleanArrayOf(),
            longArrayOf(0),
            doubleArrayOf(1.0 / 3.0),
            exactReals = listOf(exact),
        )
        val rebuilt = OpenTheoryAssignment.Rebuilt(
            OpenTheoryAssignment.Sampled(sample),
            booleanArrayOf(),
            arrayOf(bigIntOf(3)),
        )

        val checked = assertIs<LinearSourceCheck.Accepted>(
            assertNotNull(invocation.linearSource).check(rebuilt, ExecutionControl.Never),
        )

        assertEquals(listOf(BigFraction.ofLong(3), exact), checked.witness.values)
        assertTrue(checked.witness.exact)
    }

    @Test
    fun `a stopped source preparation should not construct a finite consumer or revive its scope`() {
        val source = LinearSourceProblem(listOf(LinearSourceVariable("n", true)), emptyList())
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED, cancellation = ExecutionControl { true })

        val result = invocation.solveFinite { error("stopped preparation constructed a finite consumer") }

        assertDeclined(result)
        assertNull(invocation.preparedPlan)
        assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `binding another objective should reject without changing the original source plan`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            emptyList(),
            LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
        val plan = assertNotNull(invocation.preparedPlan)

        assertFailsWith<IllegalArgumentException> { plan.withObjective(LinearObjective(constant = 2)) }

        assertSame(source.objective, plan.sourceLinearObjective)
        assertSame(source, plan.originalSource)
    }

    @Test
    fun `finite preparation should preserve original source identity and fractional maximization`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("n", true, 0L, 3L)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, oneOver(3))), oneOver(10), ObjectiveSense.MAXIMIZE),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED, maximize = true)
        val values = mutableListOf<LinearSourceWitness>()

        val result = invocation.solveFinite(SourceExecutionCallbacks(onLinearSourceIncumbent = values::add)) {
            finiteRequest(it, lpConfig = LpConfig.OFF)
        }

        assertFinite(result)
        val outcome = assertNotNull(result.linearSource)
        assertSame(source, outcome.source)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(BigFraction.ofLong(11) * BigFraction.ofLong(10).reciprocal(), outcome.incumbent?.objective)
        assertEquals(outcome.incumbent?.objective, values.last().objective)
        assertEquals(BigFraction.ofLong(30), outcome.objectiveScale)
        assertEquals(
            FiniteSolveVerdict.OPTIMAL,
            assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome).verdict,
        )
    }

    @Test
    fun `a source callback failure should leave the captured source reusable`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)), emptyList(), semantics = mpsSemantics(),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)
        val failure = IllegalStateException("source callback failed")

        val thrown = assertFailsWith<IllegalStateException> {
            SourceSetup.execute(
                SourceExecutionRequest(invocation),
                SourceExecutionCallbacks(onLinearSourceIncumbent = { throw failure }),
            )
        }
        val retry = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertSame(failure, thrown)
        assertEquals(LinearSourceConclusion.SATISFIABLE, assertNotNull(retry.linearSource).conclusion)
    }

    @Test
    fun `finite real publication should exclude a private objective column from original coordinates`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L, 1L)),
            emptyList(),
            LinearSourceObjective(
                listOf(LinearSourceTerm(0, oneOver(10))), SemanticRational.of(bigIntOf(3), bigIntOf(10)),
            ),
            mpsSemantics(SourceTolerance(absolute = oneOver(1_000_000))),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = invocation.solveFinite()

        val point = assertNotNull(assertNotNull(result.linearSource).incumbent)
        assertEquals(1, point.values.size)
        assertEquals(BigFraction.ZERO, point.values.single())
        assertEquals(BigFraction.ofDouble(0.3), point.objective)
        assertEquals(1, assertNotNull(invocation.preparedPlan).sourceRealCount)
        assertEquals(2, assertNotNull(invocation.preparedPlan).model?.numRealVars)
    }

    @Test
    fun `objective projection should not hide a refutation of exact source constraints`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 2L, 1L)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, oneOver(10)))),
            mpsSemantics(SourceTolerance(absolute = oneOver(1_000_000))),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = invocation.solveFinite()

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion)
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.nativeConclusion)
        assertTrue(outcome.nominalConstraintsExact)
        assertFalse(outcome.nominalSourceExact)
        assertNull(outcome.incumbent)
    }

    @Test
    fun `an accepted point should not inherit optimality at a different private cost value`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L, 1L)),
            emptyList(),
            LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)
        val point = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(1.0, 0.0),
            exactReals = listOf(BigFraction.ONE, BigFraction.ZERO),
        )
        val native = nativeOptimum(point, BigFraction.ZERO)

        val result = invocation.conclude(native)

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.nativeConclusion)
        assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
        assertEquals(BigFraction.ONE, outcome.incumbent?.objective)
        assertSame(native, assertLinear(result))
    }

    @Test
    fun `a finite execution stop should cover original source publication checks`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("n", true, 2L, 2L)),
            emptyList(),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)
        val points = mutableListOf<LinearSourceWitness>()

        val result = executeLinearSource(
            SourceExecutionRequest(invocation),
            SourceExecutionCallbacks(onLinearSourceIncumbent = points::add),
        ) { _, callbacks, bind ->
            assertNotNull(bind).invoke(ExecutionControl { true }, true)
            callbacks.finite.onSample(Sample(booleanArrayOf(), longArrayOf(2)))
            invocation.declined(TerminationReason.Cancelled)
        }

        assertTrue(points.isEmpty())
        assertEquals(LinearSourceConclusion.UNKNOWN, assertNotNull(result.linearSource).conclusion)
        assertEquals(TerminationReason.Cancelled, assertDeclined(result))
    }

    @Test
    fun `an additional finite acceptance filter should not refute the whole original source`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L, 1L)),
            emptyList(),
        )
        val invocation = prepareSource(source, engine = FiniteEngine.FIXED)

        val result = invocation.solveFinite { finiteRequest(it, toleranceCheck = { false }) }

        val outcome = assertNotNull(result.linearSource)
        assertFalse(outcome.nativeClaimsUnrestricted)
        assertTrue(outcome.conclusion != LinearSourceConclusion.UNSATISFIABLE)
        assertSame(source, outcome.source)
    }

    @Test
    fun `finite pure real LP presolve eliminates columns and preserves objective optimum`() {
        val source = checkNotNull(
            Mps.parse(
                """
                NAME          FINITEPRESOLVE
                ROWS
                 N  OBJ
                 E  EQ1
                 L  CAP
                COLUMNS
                 X0 OBJ 3 EQ1 1
                 X1 OBJ 1 EQ1 2 CAP 1
                 X2 OBJ 2 CAP 1
                RHS
                 RHS EQ1 6 CAP 4
                BOUNDS
                 FR B X0
                 LO B X1 1
                 LO B X2 0
                 UP B X2 5
                ENDATA
                """.trimIndent(),
            ).toLinearSourceProblem(),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions(), presolveConfig = PresolveConfig.DEFAULT),
        )

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val incumbent = assertNotNull(outcome.incumbent)
        assertEquals(BigFraction.ofLong(-2L), incumbent.objective)
        assertEquals(BigFraction.ofLong(-2L), incumbent.values[0])
        assertEquals(BigFraction.ofLong(4L), incumbent.values[1])
        assertEquals(BigFraction.ZERO, incumbent.values[2])
    }
}
