package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NumericalPolynomialExecutionPortfolioTest {

    private val binaryQuboLp = """
        Minimize
         obj: -3 x0 - 2 x1 - 4 x2 + [ 12 x0 * x1 + 10 x1 * x2 ] / 2
        Subject To
         c1: x0 + x1 + x2 <= 2
        Binary
         x0 x1 x2
        End
    """.trimIndent()

    private val infeasibleMiqpLp = """
        Minimize
         obj: x0 + [ 2 x0 * x1 ] / 2
        Subject To
         c1: x0 + x1 >= 3
        Binary
         x0 x1
        End
    """.trimIndent()

    private val continuousQpLp = """
        Minimize
         obj: -2 x0 - 2 x1 + [ 2 x0 ^ 2 + 2 x1 ^ 2 ] / 2
        Subject To
         c1: x0 + x1 <= 3
        Bounds
         0 <= x0 <= 2
         0 <= x1 <= 2
        End
    """.trimIndent()

    @Test
    fun `numerical local search should find checked solution on binary quadratic source without claiming optimal`() {
        val parsed = Lp.parse(binaryQuboLp)
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.LOCAL_SEARCH,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                executionOptions = ExecutionOptions(),
                cores = 1,
                nodeBudget = NodeBudget(100),
            ),
        )

        assertIs<SourceAnswer.Incumbent>(result.answer)
        val checked = assertNotNull(result.linearSource?.incumbent?.objective)
        assertTrue(checked.toDouble() <= -3.0 + 1e-6)
    }

    @Test
    fun `numerical local search should never claim infeasible on unsolvable quadratic source`() {
        val parsed = Lp.parse(infeasibleMiqpLp)
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.LOCAL_SEARCH,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                executionOptions = ExecutionOptions(),
                cores = 1,
                nodeBudget = NodeBudget(50),
            ),
        )

        assertIs<SourceAnswer.Undecided>(result.answer)
    }

    @Test
    fun `a short single core spatial proof should finish before the first local search walk`() {
        val invocation = prepareSource(
            SourceAttachment(Lp.parse(binaryQuboLp), ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.MIXED,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                executionOptions = ExecutionOptions(),
                cores = 1,
                nodeBudget = NodeBudget(200),
            ),
        )

        assertIs<SourceAnswer.Optimal>(result.answer)
        assertEquals(0.0, result.stats.ls.moves.sum)
    }

    @Test
    fun `a local search walk should consume the spatial incumbent after the opening plunge`() {
        val parsed = Lp.parse(
            """
                Maximize
                 obj: 0.1 b + [ 2 x * y + 2 u * v ] / 2
                Subject To
                 a: x + y + 0.25 b <= 1
                 c: u + v - 0.25 b <= 1
                Bounds
                 0 <= x <= 1
                 0 <= y <= 1
                 0 <= u <= 1
                 0 <= v <= 1
                Binary
                 b
                End
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.MIXED,
            maximize = true,
        )
        val request = assertIs<SourceProblemRoute.Polynomial>(invocation.route).request
        val tuning = EngineTuning.DEFAULT

        val result = executeNumericalPolynomial(
            invocation, request, PreparedSource.unchanged(request.resolvedModel().source, null),
            PolynomialTheoryParams(cancellation = ExecutionControl.workScheduled()),
            cores = 1,
            nodeBudget = NodeBudget(32),
            onAccepted = null,
            tuning = tuning.copy(bnb = tuning.bnb.copy(spatialPreIncumbentPlungeLimit = 4)),
        )

        val stats = assertIs<NumericalPolynomialResult.Optimization>(result).execution.result.stats
        assertTrue(stats.portfolio.arms.any { it.lifecycle.incumbentUses > 0 })
    }

    @Test
    fun `numerical mixed portfolio should prove optimum across single and multi core runs`() {
        val parsed = Lp.parse(binaryQuboLp)
        for (cores in listOf(1, 2)) {
            val invocation = prepareSource(
                SourceAttachment(parsed, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.MIXED,
            )

            val result = SourceSetup.execute(
                SourceExecutionRequest(
                    invocation = invocation,
                    executionOptions = ExecutionOptions(),
                    cores = cores,
                    nodeBudget = NodeBudget(200),
                ),
            )

            assertIs<SourceAnswer.Optimal>(result.answer)
            val checked = assertNotNull(result.linearSource?.incumbent?.objective)
            assertEquals(-7.0, checked.toDouble(), 1e-6)
        }
    }

    @Test
    fun `numerical explicit backtrack should stay LS free and prove optimum even with multiple cores`() {
        val parsed = Lp.parse(binaryQuboLp)
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                executionOptions = ExecutionOptions(),
                cores = 4,
                nodeBudget = NodeBudget(200),
            ),
        )

        assertIs<SourceAnswer.Optimal>(result.answer)
        val checked = assertNotNull(result.linearSource?.incumbent?.objective)
        assertEquals(-7.0, checked.toDouble(), 1e-6)
    }

    @Test
    fun `numerical local search should find checked solution on continuous quadratic source`() {
        val parsed = Lp.parse(continuousQpLp)
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.LOCAL_SEARCH,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                executionOptions = ExecutionOptions(),
                cores = 1,
                nodeBudget = NodeBudget(100),
            ),
        )

        assertIs<SourceAnswer.Incumbent>(result.answer)
        val checked = assertNotNull(result.linearSource?.incumbent?.objective)
        assertTrue(checked.toDouble() <= 0.0 + 1e-6)
    }

    @Test
    fun `numerical mixed portfolio should prove optimum on purely continuous quadratic source`() {
        val parsed = Lp.parse(continuousQpLp)
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.MIXED,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                executionOptions = ExecutionOptions(),
                cores = 2,
                nodeBudget = NodeBudget(200),
            ),
        )

        assertIs<SourceAnswer.Optimal>(result.answer)
        val checked = assertNotNull(result.linearSource?.incumbent?.objective)
        assertEquals(-2.0, checked.toDouble(), 1e-5)
    }

    @Test
    fun `numerical local search should enforce local search assumptions on returned incumbent`() {
        val parsed = Lp.parse(binaryQuboLp)
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.LOCAL_SEARCH,
        )
        val pinX2Zero = Assumptions.None.withInt(2, 0L)
        val polynomial = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                localSearch = LocalSearchParams(assumptions = pinX2Zero, nodeBudget = NodeBudget(80)),
            ),
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                polynomial = polynomial,
                cores = 1,
            ),
        )

        assertIs<SourceAnswer.Incumbent>(result.answer)
        val witness = assertNotNull(result.linearSource?.incumbent)
        assertEquals(BigFraction.ZERO, witness.values[2])
    }

    @Test
    fun `numerical local search should stop when configured flip limit is reached without node budget`() {
        val parsed = Lp.parse(binaryQuboLp)
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.LOCAL_SEARCH,
        )
        val polynomial = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                localSearch = LocalSearchParams(maxFlips = 12L),
            ),
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                polynomial = polynomial,
                cores = 1,
            ),
        )

        assertIs<SourceAnswer.Incumbent>(result.answer)
    }

    @Test
    fun `numerical local search should descend a multi-term binary QUBO`() {
        val n = 20
        val linear = (0 until n).joinToString(" ") { i ->
            val w = if (i % 2 == 0) -37 else 19
            if (w >= 0) "+ $w x$i" else "- ${-w} x$i"
        }
        val quad = buildList {
            for (i in 0 until n) {
                for (j in i + 1 until n) {
                    if ((i + j) % 3 == 0) {
                        val c = if (i % 2 == 0 && j % 2 == 0) -74 else 98
                        add(if (c >= 0) "+ $c x$i * x$j" else "- ${-c} x$i * x$j")
                    }
                }
            }
        }.joinToString(" ")
        val vars = (0 until n).joinToString(" ") { "x$it" }
        val lp = """
            Minimize
             obj: $linear + [ $quad ] / 2
            Subject To
            Binary
             $vars
            End
        """.trimIndent()
        val parsed = Lp.parse(lp)
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.LOCAL_SEARCH,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = invocation,
                executionOptions = ExecutionOptions(),
                cores = 1,
                nodeBudget = NodeBudget(500),
            ),
        )

        assertIs<SourceAnswer.Incumbent>(result.answer)
        val checked = assertNotNull(result.linearSource?.incumbent?.objective)
        // Setting every even variable to 1 and every odd variable to 0 scores -10*37 - 15*37 = -925.
        assertTrue(checked.toDouble() <= -900.0)
    }

    @Test
    fun `reproducible mixed numerical polynomial solve matches across repeated runs`() {
        val n = 8
        val linear = (0 until n).joinToString(" ") { i ->
            val w = if (i % 2 == 0) -17 else 11
            if (w >= 0) "+ $w x$i" else "- ${-w} x$i"
        }
        val quad = buildList {
            for (i in 0 until n) {
                for (j in i + 1 until n) {
                    if ((i + j) % 2 == 0) {
                        val c = if (i % 2 == 0 && j % 2 == 0) -20 else 28
                        add(if (c >= 0) "+ $c x$i * x$j" else "- ${-c} x$i * x$j")
                    }
                }
            }
        }.joinToString(" ")
        val vars = (0 until n).joinToString(" ") { "x$it" }
        val lp = """
            Minimize
             obj: $linear + [ $quad ] / 2
            Subject To
            Binary
             $vars
            End
        """.trimIndent()
        val parsed = Lp.parse(lp)

        fun runOnce() = SourceSetup.execute(
            SourceExecutionRequest(
                invocation = prepareSource(
                    SourceAttachment(parsed, ProblemSettings()),
                    ExecutionOperation.OPTIMIZE,
                    FiniteEngine.MIXED,
                ),
                executionOptions = ExecutionOptions(
                    ExecutionOption.reproducible(true),
                    ExecutionOption.seed(2L),
                ),
                cores = 1,
                nodeBudget = NodeBudget(32),
            ),
        )

        val first = runOnce()
        val second = runOnce()

        assertEquals(first.answer::class, second.answer::class)
        assertEquals(first.linearSource?.incumbent?.objective, second.linearSource?.incumbent?.objective)
        assertEquals(
            first.stats.portfolio.arms.map { it.label to it.work },
            second.stats.portfolio.arms.map { it.label to it.work },
        )
        assertTrue(first.stats.portfolio.arms.any { it.label == "bt/spatial-bnb" && it.work > 0L })
    }
}
