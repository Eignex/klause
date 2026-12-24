package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.finite.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.finite.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.finite.solve
import com.eignex.klause.solver.pipeline.integer.execute
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.plan.ExecutionClaimAuthority
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.NativeSourceExecution
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.pipelineRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class PreparedSourcePlanAdmissionTest(private val engine: FiniteEngine) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<FiniteEngine> =
            listOf(FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS, FiniteEngine.MIXED)
    }

    @Test
    fun `admitted strategy should solve a finite source`() {
        val source = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            AllDifferent(intArrayOf(0, 1), 0, 3),
            Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 1),
        )
        val plan = source.prepareExecutionPlan(preferFinite = true)
        var sample: Sample? = null

        val execution = FinitePipeline.solve(
            finiteRequest(
                FiniteSolveShape(
                    source, false, false, null,
                    componentPlan = assertNotNull(plan.componentPlan), preparedPlan = plan,
                ),
                engine,
                explicitPresolveConfig = true,
                lpConfig = LpConfig(),
            ),
            FiniteSolveCallbacks(onSample = { sample = it }, onImprovement = { sample = it.sample }),
        )

        val result = assertIs<FiniteSolveOutcome.Completed>(execution.outcome)
        assertEquals(FiniteSolveVerdict.SAT, result.verdict)
        val witness = assertNotNull(sample)
        assertEquals(1L, witness.intValue(0) - witness.intValue(1))
        assertAdmitted(plan, result.stats, finite = true)
    }

    @Test
    fun `admitted strategy should solve a polynomial real source`() {
        val input = SmtLibPolynomial.parse("(declare-const x Real) (assert (= (* x x) 2))").realSource()
        val request = input.pipelineRequest()

        val execution = OpenTheoryPipeline.execute(
            request,
            PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    localSearch = LocalSearchParams(randomSeed = 17, maxFlips = 12),
                    alnsIterations = 2,
                ),
            ),
            engine,
        )

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals(
            0,
            AlgebraicArithmetic().signAt(
                RationalPolynomial.of(-2, 0, 1),
                assertNotNull(witness.algebraicRealValue(0)),
            ),
        )
        assertAdmitted(request.preparedPlan, execution.result.stats)
    }

    @Test
    fun `admitted strategy should solve a nonlinear integer source`() {
        val captured = admitSmt("(declare-const n Int) (assert (= (* n n) 4))")
        val route = assertIs<SourceProblemRoute.NativeFormula>(captured.model.pipelineRoute())
        val request = assertIs<NativeSourceExecution.IntegerPolynomial>(route.execution).request

        val execution = OpenTheoryPipeline.execute(request, engine = engine)

        val value = parseBigInt(assertIs<OpenTheoryResult.Sat>(execution.result).assignment.intValue(0))
        assertEquals(parseBigInt("4"), value * value)
        assertAdmitted(request.preparedPlan, execution.result.stats)
    }

    @Test
    fun `admitted strategy should solve a mixed wide integer and real source`() {
        val open = Bits(1).also { it.set(0) }
        val wide = parseBigInt("9223372036854775808")
        val source = realProblem(
            Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, wide),
            realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0),
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), open, open),
        )
        val request = OpenTheoryRequest(source)

        val execution = assertIs<OpenTheoryExecution.Satisfy>(
            OpenTheoryPipeline.execute(
                request,
                TheoryParams(openWorkLimit = 1000, maxFlips = 20, randomSeed = 17, alnsIterations = 2),
                engine,
            ),
        )

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals("1/3", witness.realValue(0))
        assertEquals(wide.toString(), witness.intValue(0))
        assertAdmitted(request.preparedPlan, execution.result.stats)
    }

    private fun assertAdmitted(plan: PreparedSourcePlan, stats: SolveStats, finite: Boolean = false) {
        val admission = plan.capabilities.admission(engine)
        assertTrue(admission.runnable)
        if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
            assertTrue(stats.ls.moves.sum > 0 || (finite && stats.ls.incumbentViolation == 0.0))
            assertEquals(setOf(ExecutionClaimAuthority.WITNESS), admission.claimAuthorities)
        }
    }
}
