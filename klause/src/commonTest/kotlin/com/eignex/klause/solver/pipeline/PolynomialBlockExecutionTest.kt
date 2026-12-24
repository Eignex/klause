package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class PolynomialBlockExecutionTest {
    private fun executeSmt(
        script: String,
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        nonlinearInteger: NonlinearIntegerTheoryParams? = null,
        boundCancellation: ExecutionControl = ExecutionControl.Never,
    ): Pair<SourceExecutionResult.Polynomial, Map<String, Int>> {
        val parsed = admitSmt(script)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                parsed.source,
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
                boundCancellation = boundCancellation,
            ),
        )
        val request = if (nonlinearInteger != null) {
            SourceExecutionRequest(invocation, nonlinearInteger)
        } else {
            SourceExecutionRequest(invocation, polynomial = polynomial)
        }
        val result = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))
        val names = parsed.realVarNames.ifEmpty { parsed.intVarNames }
        return result to names
    }

    @Test
    fun `independent polynomial components should refute a contradictory component under a tight work cap`() {
        val decls = (0 until 5).joinToString("\n") { i ->
            "(declare-const x$i Real) (declare-const y$i Real) " +
                "(assert (= (+ (* x$i x$i) (* y$i y$i)) 2)) (assert (= (* x$i y$i) 1))"
        }
        val script = """
            $decls
            (declare-const u Real)
            (declare-const v Real)
            (assert (or (<= (+ u v) 0) (<= (+ u v) 1)))
            (assert (>= (+ u v) 2))
            (check-sat)
        """.trimIndent()

        val (execution, _) = executeSmt(
            script,
            polynomial = PolynomialTheoryParams(maximumWork = 5_000L),
            boundCancellation = ExecutionControl { true },
        )

        assertIs<OpenTheoryResult.Unsat>(execution.result.result)
    }

    @Test
    fun `independent polynomial components should join algebraic and linear witnesses`() {
        val script = """
            (declare-const x Real)
            (declare-const y Real)
            (declare-const z Real)
            (assert (= (* x x) 2))
            (assert (> x 0))
            (assert (>= y 3))
            (assert (<= y 3))
            (assert (= (* z z) 9))
            (assert (< z 0))
            (check-sat)
        """.trimIndent()

        val (execution, realNames) = executeSmt(script)

        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        val x = assertNotNull(assignment.algebraicRealValue(realNames.getValue("x")))
        val y = assertNotNull(assignment.algebraicRealValue(realNames.getValue("y")))
        val z = assertNotNull(assignment.algebraicRealValue(realNames.getValue("z")))
        val algebraic = AlgebraicArithmetic()
        assertTrue(x.lowerBound >= BigFraction.ZERO && x.upperBound > BigFraction.ZERO)
        assertTrue(x.lowerBound * x.lowerBound <= BigFraction.ofLong(2))
        assertTrue(x.upperBound * x.upperBound >= BigFraction.ofLong(2))
        assertEquals(BigFraction.ofLong(3), y.rational)
        assertEquals(0, algebraic.compare(z, algebraic.rational(BigFraction.ofLong(-3))))
    }

    @Test
    fun `independent nonlinear integer components should refute a contradictory component under a tight cap`() {
        val nonlinear = (0 until 5).joinToString("\n") { i ->
            "(declare-const x$i Int) (declare-const y$i Int) " +
                "(assert (= (* x$i y$i) 6)) (assert (>= x$i 2)) (assert (>= y$i 2))"
        }
        val script = """
            $nonlinear
            (declare-const a Int)
            (declare-const b Int)
            (assert (= (+ (* 2 a) (* 2 b)) 1))
            (check-sat)
        """.trimIndent()

        val (execution, _) = executeSmt(
            script,
            nonlinearInteger = NonlinearIntegerTheoryParams(
                maximumCandidates = 1L,
                nodeBudget = NodeBudget(10L),
            ),
            boundCancellation = ExecutionControl { true },
        )

        assertIs<OpenTheoryResult.Unsat>(execution.result.result)
    }

    @Test
    fun `independent nonlinear integer components should join integer witnesses across components`() {
        val script = """
            (declare-const x Int)
            (declare-const u Int)
            (declare-const w Int)
            (assert (= (* x x) 4))
            (assert (> x 0))
            (assert (= (* u u) 9))
            (assert (< u 0))
            (assert (>= w 7))
            (assert (<= w 7))
            (check-sat)
        """.trimIndent()

        val (execution, intNames) = executeSmt(script)

        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        assertEquals(2L, assignment.intValue(intNames.getValue("x")).toLong())
        assertEquals(-3L, assignment.intValue(intNames.getValue("u")).toLong())
        assertEquals(7L, assignment.intValue(intNames.getValue("w")).toLong())
    }

    @Test
    fun `engine specific assumptions should be respected on multi component polynomial sources`() {
        val script = """
            (declare-const b Bool)
            (declare-const x Real)
            (declare-const y Real)
            (assert (= (* x x) 4))
            (assert (=> b (> y 0)))
            (assert (=> (not b) (< y 0)))
            (assert (= (* y y) 9))
            (check-sat)
        """.trimIndent()
        val parsed = admitSmt(script)
        val boolId = parsed.boolVarNames.getValue("b")
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(parsed.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )
        val params = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                backtrack = BacktrackParams(assumptions = Assumptions(bools = mapOf(boolId to false))),
            ),
        )

        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(invocation, polynomial = params)),
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        assertEquals(false, assignment.boolValue(boolId))
        val y = assertNotNull(assignment.algebraicRealValue(parsed.realVarNames.getValue("y")))
        assertEquals(0, AlgebraicArithmetic().compare(y, AlgebraicArithmetic().rational(BigFraction.ofLong(-3))))
    }

    @Test
    fun `finite candidate limits should stay bounded across nonlinear integer components`() {
        val blocks = (0 until 5).joinToString("\n") { i ->
            "(declare-const x$i Int) (declare-const y$i Int) " +
                "(assert (= (* x$i y$i) 6)) (assert (>= x$i 2)) (assert (>= y$i 2))"
        }
        val script = """
            $blocks
            (check-sat)
        """.trimIndent()

        val (execution, _) = executeSmt(
            script,
            nonlinearInteger = NonlinearIntegerTheoryParams(maximumCandidates = 1L),
        )

        assertIs<OpenTheoryResult.Unknown>(execution.result.result)
    }

    @Test
    fun `engine cancellation should stop finite blocks mid search inside multi component polynomial sources`() {
        val vars = (0 until 7).joinToString("\n") { i ->
            "(declare-const a$i Int) (assert (>= a$i 0)) (assert (<= a$i 5))"
        }
        val distinct = buildString {
            for (i in 0 until 7) {
                for (j in i + 1 until 7) {
                    appendLine("(assert (not (= a$i a$j)))")
                }
            }
        }
        val script = """
            (declare-const x Real)
            (assert (= (* x x) 4))
            $vars
            $distinct
            (check-sat)
        """.trimIndent()
        var polls = 0
        val cancelAfterEntry = ExecutionControl { ++polls > 200 }

        val (execution, _) = executeSmt(
            script,
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    backtrack = BacktrackParams(
                        cancellation = cancelAfterEntry,
                        propagationCancelFloor = 1,
                    ),
                ),
            ),
        )

        val unknown = assertIs<OpenTheoryResult.Unknown>(execution.result.result)
        assertEquals(TerminationReason.Cancelled, unknown.reason)
    }

    @Test
    fun `custom component factory should constrain source coordinates on multi component polynomial sources`() {
        val script = """
            (declare-const b0 Bool)
            (declare-const b1 Bool)
            (declare-const b2 Bool)
            (declare-const x Real)
            (assert (= (* x x) 4))
            (assert (=> b0 (> x 0)))
            (assert (=> (not b0) (< x 0)))
            (assert b1)
            (assert (or b1 b2))
            (check-sat)
        """.trimIndent()
        val parsed = admitSmt(script)
        val b0Id = parsed.boolVarNames.getValue("b0")
        val b1Id = parsed.boolVarNames.getValue("b1")
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(parsed.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )
        val forbidB0True = object : SearchComponent {
            override fun check(context: SearchContext): ComponentCheck =
                if (context.boolValue(b0Id) == false) ComponentCheck.Feasible else ComponentCheck.Infeasible()
        }
        val params = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                backtrack = BacktrackParams(componentFactory = { listOf(forbidB0True) }),
            ),
        )

        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(invocation, polynomial = params)),
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        assertEquals(false, assignment.boolValue(b0Id))
        assertEquals(true, assignment.boolValue(b1Id))
        val x = assertNotNull(assignment.algebraicRealValue(parsed.realVarNames.getValue("x")))
        assertEquals(0, AlgebraicArithmetic().compare(x, AlgebraicArithmetic().rational(BigFraction.ofLong(-2))))
    }

    @Test
    fun `backtrack instruction cap should bound linear blocks inside multi component polynomial sources`() {
        val vars = (0 until 7).joinToString("\n") { i ->
            "(declare-const y$i Real) (assert (or (= y$i 0) (= y$i 1) (= y$i 2) (= y$i 3) (= y$i 4) (= y$i 5)))"
        }
        val distinct = buildString {
            for (i in 0 until 7) {
                for (j in i + 1 until 7) {
                    appendLine("(assert (or (< y$i y$j) (> y$i y$j)))")
                }
            }
        }
        val script = """
            (declare-const x Real)
            (assert (= (* x x) 4))
            $vars
            $distinct
            (check-sat)
        """.trimIndent()

        val (execution, _) = executeSmt(
            script,
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    backtrack = BacktrackParams(maxInstructions = 4L),
                ),
            ),
        )

        assertIs<OpenTheoryResult.Unknown>(execution.result.result)
    }

    @Test
    fun `inactive local search limits should not stop backtrack polynomial block execution`() {
        val script = """
            (declare-const x Real)
            (declare-const y Real)
            (assert (= (* x x) 4))
            (assert (= (* y y) 9))
            (check-sat)
        """.trimIndent()

        val (execution, _) = executeSmt(
            script,
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    localSearch = LocalSearchParams(maxFlips = 0L, maxInstructions = 0L),
                ),
            ),
        )

        assertIs<OpenTheoryResult.Sat>(execution.result.result)
    }
}
