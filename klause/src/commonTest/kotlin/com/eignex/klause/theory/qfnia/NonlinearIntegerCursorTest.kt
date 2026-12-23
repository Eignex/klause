package com.eignex.klause.theory.qfnia

import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NonlinearIntegerCursorTest {
    @Test
    fun `large power deductions should leave funding for an integral witness`() {
        val parsed = SmtLibPolynomial.parse("""
            (declare-const x Int) (declare-const y Int) (declare-const z Int) (declare-const w Int)
            (assert (= (+ (^ x 2147483646) (^ y 2147483646) (^ z 2147483646) (^ w 2147483646)) 4))
        """.trimIndent(), allowIntegers = true)
        val source = NonlinearIntegerProblem(parsed.formula, parsed.realCount, parsed.boolCount,
            parsed.intVarNames, parsed.realVarNames, parsed.boolVarNames)

        val result = solveNonlinearIntegers(source,
            NonlinearIntegerParams(arithmetic = QfNraParams(maximumWork = 1_000_000)))

        assertIs<QfNraResult.Satisfiable>(result.result)
        assertTrue(result.stats.polynomial.workSpent <= 1_000_000L)
    }

    @Test
    fun `square bounds should reach an integral candidate within one local attempt`() {
        val parsed = SmtLibPolynomial.parse("""
            (declare-const x Int) (declare-const r Real)
            (assert (and (>= x 0) (<= x 10) (>= r 3) (= (* r r) x)))
        """.trimIndent(), allowIntegers = true)
        val source = NonlinearIntegerProblem(parsed.formula, parsed.realCount, parsed.boolCount,
            parsed.intVarNames, parsed.realVarNames, parsed.boolVarNames)

        val result = solveNonlinearIntegers(source, NonlinearIntegerParams(
            maximumCandidates = 1, strategy = NonlinearIntegerStrategy.LOCAL_SEARCH))

        val witness = assertIs<QfNraResult.Satisfiable>(result.result)
        assertEquals(BigFraction.ofLong(9), witness.assignment.realValue(0).rational)
        assertEquals(1L, result.stats.candidates)
    }

    @Test
    fun `an open integer window should remain unknown when its real relaxation is satisfiable`() {
        val parsed = SmtLibPolynomial.parse("(declare-const n Int) (assert (= (* n n n) 2))", allowIntegers = true)
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )
        val condition = PolynomialCondition(lower = mapOf(0 to BigFraction.ZERO))

        val execution = solveNonlinearIntegers(
            source,
            NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.SEARCH, maximumCandidates = 4),
            condition,
        )

        assertIs<QfNraResult.Unknown>(execution.result)
    }

    @Test
    fun `wider condition should preserve a witness outside an earlier refuted window`() {
        val parsed = SmtLibPolynomial.parse("(declare-const n Int) (assert (= (* n n) 4))", allowIntegers = true)
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )
        val params = NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.SEARCH)
        val lower = mapOf(0 to BigFraction.ZERO)
        val narrow = solveNonlinearIntegers(
            source,
            params,
            PolynomialCondition(
                lower = lower,
                upper = mapOf(0 to BigFraction.ONE),
            ),
        )
        assertIs<QfNraResult.Unsatisfiable>(narrow.result)

        val widened = solveNonlinearIntegers(
            source,
            params,
            PolynomialCondition(
                lower = lower,
                upper = mapOf(0 to BigFraction.ofLong(2)),
            ),
        )

        val witness = assertIs<QfNraResult.Satisfiable>(widened.result).assignment
        assertEquals(BigFraction.ofLong(2), witness.realValue(0).rational)
    }

    @Test
    fun `failed tuple should preserve satisfiable neighbors under opposite Boolean conditions`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const n Int) (declare-const r Real) (declare-const b Bool) " +
                "(assert (= (* n n) 1)) (assert (= (* r r) 0)) " +
                "(assert (or (and b (< n 0)) (and (not b) (> n 0))))",
            allowIntegers = true,
        )
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )
        for ((pin, expected) in listOf(true to BigFraction.MINUS_ONE, false to BigFraction.ONE)) {
            NonlinearIntegerCursor(
                source,
                NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.LOCAL_SEARCH, maximumCandidates = 2),
                PolynomialCondition(bools = mapOf(0 to pin)),
            ).use { cursor ->
                val execution = cursor.runSlice(maximumCandidates = 1) ?: requireNotNull(cursor.runSlice())
                val witness = assertIs<QfNraResult.Satisfiable>(execution.result).assignment

                assertEquals(expected, witness.realValue(0).rational)
                assertEquals(BigFraction.ZERO, witness.realValue(1).rational)
                assertEquals(pin, witness.boolValue(0))
            }
        }
    }

    @Test
    fun `candidate slices should preserve traversal and cumulative arithmetic work`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Int) (assert (= (* x x x) 2))", allowIntegers = true)
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )
        val params = NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.SEARCH, maximumCandidates = 3)
        val whole = solveNonlinearIntegers(source, params)

        NonlinearIntegerCursor(source, params, PolynomialCondition()).use { cursor ->
            assertNull(cursor.runSlice(maximumCandidates = 1))
            assertEquals(1L, cursor.stats.candidates)
            assertNull(cursor.runSlice(maximumCandidates = 1))
            val sliced = requireNotNull(cursor.runSlice(maximumCandidates = 1))

            assertIs<QfNraResult.Unknown>(sliced.result)
            assertEquals(whole.stats, sliced.stats)
            assertEquals(sliced, cursor.runSlice())
        }
    }

    @Test
    fun `cancelled sibling turn should preserve the pending integer tuple`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Int) (assert (= (* x x x) 2))", allowIntegers = true)
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )
        val params = NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.SEARCH, maximumCandidates = 2)
        val whole = solveNonlinearIntegers(source, params)

        NonlinearIntegerCursor(source, params, PolynomialCondition()).use { cursor ->
            assertNull(cursor.runSlice(maximumCandidates = 1))
            val before = cursor.stats
            assertNull(cursor.runSlice(ExecutionControl { true }, 1))
            assertEquals(before, cursor.stats)
            val resumed = requireNotNull(cursor.runSlice(maximumCandidates = 1))

            assertEquals(whole.stats, resumed.stats)
            assertIs<QfNraResult.Unknown>(resumed.result)
        }
    }

    @Test
    fun `paused heuristic should retain proposals and random state`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Int) (assert (= (* x x x) 2))", allowIntegers = true)
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )
        for (strategy in listOf(NonlinearIntegerStrategy.LOCAL_SEARCH, NonlinearIntegerStrategy.ALNS)) {
            val params = NonlinearIntegerParams(strategy = strategy, maximumCandidates = 2, seed = 7)
            val whole = solveNonlinearIntegers(source, params)

            NonlinearIntegerCursor(source, params, PolynomialCondition()).use { cursor ->
                assertNull(cursor.runSlice(maximumCandidates = 1))
                val sliced = requireNotNull(cursor.runSlice(maximumCandidates = 1))

                assertIs<QfNraResult.Unknown>(sliced.result)
                assertEquals(whole.stats, sliced.stats)
                assertTrue(sliced.stats.moves > 0)
            }
        }
    }

    @Test
    fun `a bounded box should be refuted once every tuple in it fails`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (assert (= (* x y) 13)) " +
                "(assert (and (>= x 2) (<= x 5) (>= y 2) (<= y 5)))",
            allowIntegers = true,
        )
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )

        val execution = solveNonlinearIntegers(source, NonlinearIntegerParams(
            strategy = NonlinearIntegerStrategy.SEARCH, maximumCandidates = 1000,
        ))

        assertIs<QfNraResult.Unsatisfiable>(execution.result)
    }

    @Test
    fun `zero candidate slice should not construct arithmetic state`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Int) (assert (= (* x x) 4))", allowIntegers = true)
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )
        var charged = 0L
        val lifetime = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }
        val cursor = NonlinearIntegerCursor(
            source,
            NonlinearIntegerParams(
                arithmetic = QfNraParams(cancellation = lifetime),
                strategy = NonlinearIntegerStrategy.SEARCH,
            ),
            PolynomialCondition(),
        )

        assertNull(cursor.runSlice(maximumCandidates = 0))
        assertEquals(0L, charged)
        cursor.close()
        cursor.close()
        assertFailsWith<IllegalStateException> { cursor.runSlice() }
    }

    @Test
    fun `closing completed cursor should preserve captured exact witness`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Int) (assert (= x 100000000000000000000))",
            allowIntegers = true,
        )
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )
        val cursor = NonlinearIntegerCursor(
            source,
            NonlinearIntegerParams(
                strategy = NonlinearIntegerStrategy.SEARCH,
            ),
            PolynomialCondition(),
        )
        val witness = assertIs<QfNraResult.Satisfiable>(requireNotNull(cursor.runSlice()).result).assignment

        cursor.close()

        assertEquals("100000000000000000000", witness.realValue(0).rational.toString())
    }

    @Test
    fun `slice cancellation during initialization pauses and resumes to refutation`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (assert (= (+ (* x x) (* y y) 1) 0))",
            allowIntegers = true,
        )
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )

        NonlinearIntegerCursor(
            source,
            NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.SEARCH),
            PolynomialCondition(),
        ).use { cursor ->
            var polls = 0
            val first = cursor.runSlice(ExecutionControl { ++polls >= 4 })
            assertNull(first)
            val resumed = requireNotNull(cursor.runSlice())
            assertIs<QfNraResult.Unsatisfiable>(resumed.result)
        }
    }

    @Test
    fun `slice cancellation during candidate check pauses without losing the witness`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const r Real) " +
                "(assert (and (>= x 0) (<= x 3) (>= r 1) (= (* r r) (+ x 2))))",
            allowIntegers = true,
        )
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )

        NonlinearIntegerCursor(
            source,
            NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.LOCAL_SEARCH, maximumCandidates = 1),
            PolynomialCondition(),
        ).use { cursor ->
            var slices = 0
            var completed: NonlinearIntegerExecution? = null
            while (completed == null && slices < 1000) {
                var polls = 0
                slices++
                completed = cursor.runSlice(ExecutionControl { ++polls >= 3 })
            }
            assertTrue(slices in 3..999)
            val witness = assertIs<QfNraResult.Satisfiable>(requireNotNull(completed).result).assignment
            assertEquals(BigFraction.ZERO, witness.realValue(0).rational)
        }
    }

    @Test
    fun `constant short slice budget advances a pending polynomial query to completion`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (= (+ (* x x) (* y y) (- 5)) 0)) (assert (>= x 1)) (assert (>= y 2))",
            allowIntegers = true,
        )
        val source = NonlinearIntegerProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.intVarNames,
            parsed.realVarNames,
            parsed.boolVarNames,
        )

        NonlinearIntegerCursor(
            source,
            NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.SEARCH),
            PolynomialCondition(),
        ).use { cursor ->
            var slices = 0
            var completed: NonlinearIntegerExecution? = null
            while (completed == null && slices < 1000) {
                var polls = 0
                slices++
                completed = cursor.runSlice(ExecutionControl { ++polls >= 3 })
            }
            assertTrue(slices in 2..999)
            val witness = assertIs<QfNraResult.Satisfiable>(requireNotNull(completed).result).assignment
            assertEquals(BigFraction.ONE, witness.realValue(0).rational)
            assertEquals(BigFraction.ofLong(2), witness.realValue(1).rational)
        }
    }
}
