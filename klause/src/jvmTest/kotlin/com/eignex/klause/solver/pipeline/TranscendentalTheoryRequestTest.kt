package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class TranscendentalTheoryRequestTest(private val engine: FiniteEngine) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<Array<FiniteEngine>> = listOf(
            FiniteEngine.BACKTRACK,
            FiniteEngine.LOCAL_SEARCH,
            FiniteEngine.ALNS,
            FiniteEngine.MIXED,
        ).map { arrayOf(it) }
    }

    @Test
    fun `every strategy should publish an exact symbolic inverse witness`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val source = TranscendentalProblem(
            TranscendentalFormula.Atom(exp, PolynomialRelation.EQ, constant(2)),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )
        val params = params()

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, engine)

        val result = assertIs<OpenTheoryResult.Sat>(execution.result)
        assertEquals("log(2)", result.assignment.realValue(0))
        assertIs<TranscendentalAssignment>(result.assignment)
        if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
            assertTrue(result.stats.ls.moves.sum > 0)
        }
    }

    @Test
    fun `every strategy should publish a wide open integer beside a finite peer`() {
        val u = TranscendentalExpression.Variable(SourceRealId(0))
        val a = TranscendentalExpression.Variable(SourceRealId(1))
        val r = TranscendentalExpression.Variable(SourceRealId(3))
        val source = TranscendentalProblem(TranscendentalFormula.Atom(
            TranscendentalExpression.Function(TranscendentalFunction.EXP, r), PolynomialRelation.EQ,
            TranscendentalExpression.Sum(listOf(u, a, constant(-Long.MAX_VALUE)))),
            linkedMapOf("u" to 0, "a" to 1, "b" to 2), mapOf("r" to 3), emptyMap())
            .withFactors(Problem(0, 3, arrayOf(IntDomain(1, 1), IntDomain(0, 1), IntDomain(1, 1)),
                arrayOf(AllDifferent(intArrayOf(1, 2), 0, 2)), openIntHi = booleanArrayOf(true, false, false),
                numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(0.0)))

        val params = params()
        val controls = params.copy(strategy = params.strategy.copy(
            backtrack = params.strategy.backtrack.copy(solutionPhasing = true)))

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), controls, engine)

        val point = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals("9223372036854775808", point.intValue(0))
        assertEquals("0", point.intValue(1))
        assertEquals("1", point.intValue(2))
        assertEquals("0", point.realValue(0))
    }

    @Test
    fun `only traversal should publish a whole source refutation`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val source = TranscendentalProblem(
            TranscendentalFormula.Atom(exp, PolynomialRelation.LE, constant(0)),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params().copy(maximumWork = 2_000), engine)

        if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
            assertIs<OpenTheoryResult.Unknown>(execution.result)
        } else {
            assertIs<OpenTheoryResult.Unsat>(execution.result)
        }
    }

    @Test
    fun `strict invocation bounds should survive symbolic repairs`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val source = TranscendentalProblem(
            TranscendentalFormula.Atom(exp, PolynomialRelation.EQ, constant(1)),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )
        val params = params().copy(realLower = mapOf(0 to BigFraction.ZERO), strictRealLower = setOf(0))

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, engine)

        assertTrue(execution.result !is OpenTheoryResult.Sat)
    }

    @Test
    fun `zero native allowance should prevent source entry in every strategy`() {
        val source = TranscendentalProblem(TranscendentalFormula.Constant(true), emptyMap(), emptyMap(), emptyMap())

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params().copy(maximumWork = 0), engine)

        assertIs<OpenTheoryResult.Unknown>(execution.result)
        assertEquals(0L, execution.workSpent)
    }

    @Test
    fun `strategy cancellation should stop native work during an active completion`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val source = TranscendentalProblem(
            TranscendentalFormula.Atom(
                TranscendentalExpression.Function(TranscendentalFunction.EXP, x),
                PolynomialRelation.EQ,
                constant(2),
            ),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )
        var charged = 0L
        var signalledAt: Long? = null
        val meter = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val accounting: WorkMeter get() = WorkMeter {
                charged += it
                if (charged >= 8 && signalledAt == null) signalledAt = charged
            }
        }
        val cancelled = ExecutionControl { signalledAt != null }
        val controls = params()
        val params = controls.copy(
            cancellation = meter,
            strategy = controls.strategy.copy(
                backtrack = controls.strategy.backtrack.copy(cancellation = cancelled),
                localSearch = controls.strategy.localSearch.copy(cancellation = cancelled),
            ),
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, engine)

        assertIs<OpenTheoryResult.Unknown>(execution.result)
        assertTrue(execution.workSpent - checkNotNull(signalledAt) in 0L..64L,
            "work=${execution.workSpent}, stop=$signalledAt")
        assertEquals(execution.workSpent, charged)
    }

    @Test
    fun `unbound component factories should decline without executing user code`() {
        val source = TranscendentalProblem(TranscendentalFormula.Constant(true), emptyMap(), emptyMap(), emptyMap())
        var calls = 0
        val controls = params()
        val params = controls.copy(
            strategy = controls.strategy.copy(
                backtrack = controls.strategy.backtrack.copy(componentFactory = {
                    calls++
                    emptyList()
                }),
            ),
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, engine)

        assertEquals(TerminationReason.Unsupported, assertIs<OpenTheoryResult.Unknown>(execution.result).reason)
        assertEquals(0L, execution.workSpent)
        assertEquals(0, calls)
    }

    @Test
    fun `mixed execution should keep or explicitly decline backend pins`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val source = TranscendentalProblem(
            TranscendentalFormula.And(
                listOf(
                    TranscendentalFormula.BooleanVariable(SourceBoolId(0)),
                    TranscendentalFormula.Atom(
                        TranscendentalExpression.Function(TranscendentalFunction.EXP, x),
                        PolynomialRelation.EQ,
                        constant(2),
                    ),
                ),
            ),
            emptyMap(),
            mapOf("x" to 0),
            mapOf("b" to 0),
        )
        val pins = Assumptions.None.withBool(0, false)
        val controls = params()
        val params = controls.copy(
            strategy = controls.strategy.copy(
                backtrack = controls.strategy.backtrack.copy(assumptions = pins),
                localSearch = controls.strategy.localSearch.copy(assumptions = pins),
            ),
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, engine)

        assertTrue(execution.result !is OpenTheoryResult.Sat)
        if (engine == FiniteEngine.MIXED) {
            assertEquals(TerminationReason.Unsupported, assertIs<OpenTheoryResult.Unknown>(execution.result).reason)
        }
    }

    @Test
    fun `active finite event hooks should explicitly decline source execution`() {
        val source = TranscendentalProblem(TranscendentalFormula.Constant(true), emptyMap(), emptyMap(), emptyMap())
        var calls = 0
        val controls = params()
        val params = controls.copy(
            strategy = controls.strategy.copy(
                backtrack = controls.strategy.backtrack.copy(onEvent = { calls++ }),
                localSearch = controls.strategy.localSearch.copy(onEvent = { calls++ }),
            ),
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, engine)

        assertEquals(TerminationReason.Unsupported, assertIs<OpenTheoryResult.Unknown>(execution.result).reason)
        assertEquals(0L, execution.workSpent)
        assertEquals(0, calls)
    }

    private fun params(): TranscendentalTheoryParams = TranscendentalTheoryParams(
        maximumWork = 20000,
        maximumDepth = 0,
        strategy = PolynomialStrategyParams(
            localSearch = LocalSearchParams(maxFlips = 16, maxInstructions = 20000, randomSeed = 17),
            alnsIterations = 8,
        ),
    )

    private fun constant(value: Long): TranscendentalExpression.Constant {
        val fraction = BigFraction.ofLong(value)
        return TranscendentalExpression.Constant(PolynomialExpression.Constant.of(fraction.num, fraction.den))
    }
}
