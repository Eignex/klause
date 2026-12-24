package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class IndependentLinearSourceTest {
    @Test
    fun `a linear source publishes only the joined optimum under its arithmetic policy`() {
        for (tolerance in listOf(SourceTolerance(), SourceTolerance(absolute = oneOver(1_000_000)))) {
            val source = LinearSourceProblem(
                List(4) { sourceVariable("x$it", true, 0L, 3L) },
                listOf(0, 2).map { first ->
                    sourceRow(first to 1L, first + 1 to 1L, lower = 2L)
                },
                LinearSourceObjective(List(4) { LinearSourceTerm(it, SemanticRational.ofLong(it + 1L)) },
                    sense = ObjectiveSense.MINIMIZE),
                mpsSemantics(tolerance),
            )
            val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE)
            val published = ArrayList<BigFraction?>()

            val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(),
                presolveConfig = PresolveConfig.NONE), SourceExecutionCallbacks(onLinearSourceIncumbent = {
                published.add(it.objective)
            }))

            assertEquals(LinearSourceConclusion.OPTIMAL, result.linearSource?.conclusion)
            val values = published.filterNotNull()
            assertEquals(published.size, values.size)
            assertEquals(BigFraction.ofLong(8), values.last())
            for (i in 1 until values.size) assertEquals(true, values[i] < values[i - 1])
            val finite = assertIs<SourceExecutionResult.Finite>(result)
            val solved = assertIs<FiniteSolveOutcome.Completed>(finite.result.outcome)
            assertEquals(FiniteSolveVerdict.OPTIMAL, solved.verdict)
            if (tolerance.isExact) assertEquals(BigFraction.ofLong(8), result.linearSource?.nativeObjectiveBound?.value)
        }
    }

    @Test
    fun `an unprojectable row should retain an independent exact refutation`() {
        for (sense in ObjectiveSense.entries) {
            val source = unitColumns(unprojectableRow(), sourceRow(1 to 1L, lower = 2L),
                objective = LinearSourceObjective(sourceTerms(0 to 1L, 1 to 1L), sense = sense))
            val invocation = prepareSource(
                source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, maximize = sense == ObjectiveSense.MAXIMIZE,
            )

            val result = invocation.solveFinite {
                error("an unprojectable source cannot construct a finite consumer")
            }

            val outcome = assertNotNull(result.linearSource)
            assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion)
            assertNull(outcome.incumbent)
        }
    }

    @Test
    fun `a satisfied component should leave an unprojectable source undecided`() {
        val invocation = prepareSource(unitColumns(unprojectableRow()), engine = FiniteEngine.MIXED)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.UNKNOWN, outcome.conclusion)
        assertNull(outcome.incumbent)
    }

    @Test
    fun `a coupled unprojectable row should keep its component unavailable`() {
        val coupled = unprojectableRow(LinearSourceTerm(1, SemanticRational.ONE))
        val source = unitColumns(coupled, sourceRow(1 to 1L, lower = 2L))
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertEquals(TerminationReason.Unsupported, assertIs<SourceExecutionResult.Declined>(result).reason)
        assertEquals(LinearSourceConclusion.UNKNOWN, assertNotNull(result.linearSource).conclusion)
    }

    @Test
    fun `positive tolerance should withhold a nominal independent refutation`() {
        val beyondOne = LinearSourceRow(sourceTerms(1 to 1L),
            lower = SemanticRational.of(bigIntOf(100_000_001), bigIntOf(100_000_000)))
        val source = unitColumns(unprojectableRow(), beyondOne, tolerance = SourceTolerance(oneOver(10_000_000)))
        assertIs<LinearSourceCheck.Accepted>(checkLinearSourceWitness(source,
            listOf(BigFraction.ZERO, BigFraction.ONE), ExecutionControl.Never))
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertEquals(TerminationReason.Unsupported, assertIs<SourceExecutionResult.Declined>(result).reason)
        assertEquals(LinearSourceConclusion.UNKNOWN, assertNotNull(result.linearSource).conclusion)
    }

    @Test
    fun `cancellation should withhold an independent linear refutation`() {
        val source = unitColumns(unprojectableRow(), sourceRow(1 to 1L, lower = 2L))
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            theory = TheoryParams(cancellation = ExecutionControl { true })))

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.UNKNOWN, outcome.conclusion)
        assertNull(outcome.incumbent)
        val execution = assertIs<SourceExecutionResult.Linear>(result).result
        val verdict = assertIs<OpenTheoryResult.Unknown>(assertIs<OpenTheoryExecution.Satisfy>(execution).result)
        assertEquals(TerminationReason.Cancelled, verdict.reason)
    }

    // At least -1/10 over a coefficient on column 0 that rounds to zero in binary64.
    private fun unprojectableRow(vararg others: LinearSourceTerm): LinearSourceRow {
        val tiny = LinearSourceTerm(0, SemanticRational.of(BIG_ONE, parseBigInt("1" + "0".repeat(400))))
        return LinearSourceRow(listOf(tiny, *others), lower = SemanticRational.of(bigIntOf(-1), bigIntOf(10)))
    }

    private fun unitColumns(
        vararg rows: LinearSourceRow,
        objective: LinearSourceObjective? = null,
        tolerance: SourceTolerance = SourceTolerance(),
    ) = LinearSourceProblem(
        listOf(sourceVariable("x", false, 0L, 1L), sourceVariable("y", false, 0L, 1L)),
        rows.toList(), objective, mpsSemantics(tolerance),
    )
}
