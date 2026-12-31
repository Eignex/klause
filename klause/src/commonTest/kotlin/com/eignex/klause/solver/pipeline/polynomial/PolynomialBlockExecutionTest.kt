package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class PolynomialBlockExecutionTest {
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

        val (result, _) = executeSmt(
            script,
            polynomial = PolynomialTheoryParams(maximumWork = 5_000L),
            boundCancellation = ExecutionControl { true },
        )

        assertIs<OpenTheoryResult.Unsat>(result)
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

        val (result, realNames) = executeSmt(script)

        val assignment = assertIs<OpenTheoryResult.Sat>(result).assignment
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

        val execution = assertPolynomial(
            SourceSetup.execute(SourceExecutionRequest(invocation, polynomial = params)),
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(execution).assignment
        assertEquals(false, assignment.boolValue(boolId))
        val y = assertNotNull(assignment.algebraicRealValue(parsed.realVarNames.getValue("y")))
        assertEquals(0, AlgebraicArithmetic().compare(y, AlgebraicArithmetic().rational(BigFraction.ofLong(-3))))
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

        val (result, _) = executeSmt(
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

        val unknown = assertIs<OpenTheoryResult.Unknown>(result)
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

        val execution = assertPolynomial(
            SourceSetup.execute(SourceExecutionRequest(invocation, polynomial = params)),
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(execution).assignment
        assertEquals(false, assignment.boolValue(b0Id))
        assertEquals(true, assignment.boolValue(b1Id))
        val x = assertNotNull(assignment.algebraicRealValue(parsed.realVarNames.getValue("x")))
        assertEquals(0, AlgebraicArithmetic().compare(x, AlgebraicArithmetic().rational(BigFraction.ofLong(-2))))
    }

    @Test
    fun `backtrack instruction cap should bound linear blocks inside multi component polynomial sources`() {
        val vars = (0 until 5).joinToString("\n") { i ->
            "(declare-const y$i Real) (assert (or (= y$i 0) (= y$i 1) (= y$i 2) (= y$i 3)))"
        }
        val distinct = buildString {
            for (i in 0 until 5) {
                for (j in i + 1 until 5) {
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

        val (result, _) = executeSmt(
            script,
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    backtrack = BacktrackParams(maxInstructions = 4L),
                ),
            ),
        )

        assertIs<OpenTheoryResult.Unknown>(result)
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

        val (result, _) = executeSmt(
            script,
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    localSearch = LocalSearchParams(maxFlips = 0L, maxInstructions = 0L),
                ),
            ),
        )

        assertIs<OpenTheoryResult.Sat>(result)
    }

    @Test
    fun `many disconnected trivial and batched Boolean blocks should join with a polynomial witness`() {
        val trivialCount = 300
        val batchedCount = 200
        val script = buildString {
            appendLine("(declare-const x Real)")
            appendLine("(assert (= (* x x) 2))")
            appendLine("(assert (> x 0))")
            for (i in 0 until trivialCount) {
                appendLine("(declare-const t${i}a Bool) (declare-const t${i}b Bool)")
                appendLine("(assert (or t${i}a (not t${i}b)))")
            }
            for (i in 0 until batchedCount) {
                appendLine("(declare-const m${i}a Bool) (declare-const m${i}b Bool)")
                appendLine("(assert (or m${i}a m${i}b))")
                appendLine("(assert (or (not m${i}a) (not m${i}b)))")
            }
            appendLine("(check-sat)")
        }
        val parsed = admitSmt(script)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(parsed.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )

        val execution = assertPolynomial(
            SourceSetup.execute(SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.NONE)),
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(execution).assignment
        val x = assertNotNull(assignment.algebraicRealValue(parsed.realVarNames.getValue("x")))
        assertTrue(x.lowerBound >= BigFraction.ZERO && x.upperBound > BigFraction.ZERO)
        assertTrue(x.lowerBound * x.lowerBound <= BigFraction.ofLong(2))
        assertTrue(x.upperBound * x.upperBound >= BigFraction.ofLong(2))
        for (i in 0 until trivialCount) {
            val a = assignment.boolValue(parsed.boolVarNames.getValue("t${i}a"))
            val b = assignment.boolValue(parsed.boolVarNames.getValue("t${i}b"))
            assertTrue(a || !b)
        }
        for (i in 0 until batchedCount) {
            val a = assignment.boolValue(parsed.boolVarNames.getValue("m${i}a"))
            val b = assignment.boolValue(parsed.boolVarNames.getValue("m${i}b"))
            assertTrue(a xor b)
        }
    }

    @Test
    fun `an unsatisfiable batched Boolean block beside many trivial and polynomial blocks should refute`() {
        val script = buildString {
            appendLine("(declare-const x Real)")
            appendLine("(assert (= (* x x) 4))")
            for (i in 0 until 200) {
                appendLine("(declare-const t$i Bool) (declare-const u$i Bool)")
                appendLine("(assert (or t$i u$i))")
            }
            for (i in 0 until 50) {
                appendLine("(declare-const p$i Bool) (declare-const q$i Bool)")
                appendLine("(assert (or p$i q$i))")
                appendLine("(assert (or (not p$i) (not q$i)))")
            }
            appendLine("(declare-const c0 Bool) (declare-const c1 Bool)")
            appendLine("(assert (or c0 c1))")
            appendLine("(assert (or (not c0) c1))")
            appendLine("(assert (or c0 (not c1)))")
            appendLine("(assert (or (not c0) (not c1)))")
            appendLine("(check-sat)")
        }

        val parsed = admitSmt(script)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(parsed.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )

        val result = assertPolynomial(
            SourceSetup.execute(SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.NONE)),
        )

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `an unsatisfiable trivial clause block beside many trivial and polynomial blocks should refute`() {
        val factors = buildList<Factor> {
            add(Product.real(0, 0, 1))
            add(
                Linear.exact(
                    intArrayOf(Term.ofRealVar(1)),
                    listOf(BigFraction.ONE),
                    LinearOp.EQ,
                    BigFraction.ofLong(4),
                ),
            )
            for (i in 0 until 200) {
                add(Clause(intArrayOf(Lit.make(2 * i, true), Lit.make(2 * i + 1, true))))
            }
            add(Clause(intArrayOf(Lit.make(400, true))))
            add(Clause(intArrayOf(Lit.make(400, false))))
        }
        val problem = Problem(
            numBoolVars = 401,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors.toTypedArray(),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(SourceAttachment(problem), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )

        val result = assertPolynomial(
            SourceSetup.execute(SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.NONE)),
        )

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `many disconnected bounded integer blocks beside a polynomial block should produce a valid witness`() {
        val intBlocks = 120
        val script = buildString {
            appendLine("(declare-const x Real)")
            appendLine("(assert (= (* x x) 9))")
            appendLine("(assert (< x 0))")
            for (i in 0 until intBlocks) {
                appendLine("(declare-const k$i Int)")
                appendLine("(assert (>= k$i 0)) (assert (<= k$i 2))")
                appendLine("(assert (not (= k$i 0))) (assert (not (= k$i 2)))")
            }
            appendLine("(check-sat)")
        }
        val parsed = admitSmt(script)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(parsed.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )

        val execution = assertPolynomial(
            SourceSetup.execute(SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.NONE)),
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(execution).assignment
        val x = assertNotNull(assignment.algebraicRealValue(parsed.realVarNames.getValue("x")))
        assertEquals(0, AlgebraicArithmetic().compare(x, AlgebraicArithmetic().rational(BigFraction.ofLong(-3))))
        for (i in 0 until intBlocks) {
            assertEquals("1", assignment.intValue(parsed.intVarNames.getValue("k$i")))
        }
    }

    @Test
    fun `cancellation should stop execution while resolving many disconnected trivial Boolean blocks`() {
        val script = buildString {
            appendLine("(declare-const x Real)")
            appendLine("(assert (= (* x x) 4))")
            for (i in 0 until 1_500) {
                appendLine("(declare-const b${i}a Bool) (declare-const b${i}b Bool)")
                appendLine("(assert (or b${i}a b${i}b))")
            }
            appendLine("(check-sat)")
        }
        val parsed = admitSmt(script)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(parsed.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )
        var polls = 0
        val cancelEarly = ExecutionControl { ++polls > 3 }

        val result = assertPolynomial(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    polynomial = PolynomialTheoryParams(cancellation = cancelEarly),
                    presolveConfig = PresolveConfig.NONE,
                ),
            ),
        )

        val unknown = assertIs<OpenTheoryResult.Unknown>(result)
        assertEquals(TerminationReason.Cancelled, unknown.reason)
        assertFalse(unknown.stats.run.timedOut)
    }
}
