package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.exactRational
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SmtLibRealTest {
    @Test
    fun `identical folded real comparisons should share one predicate literal`() {
        val source = admitPredicates("(= a (<= x 1.0))", "(= b (<= (+ x 0.0) 1.0))")

        val predicates = source.model.factors.filterIsInstance<Linear>()
            .filter { it.activator != LinearRow.ALWAYS }

        assertEquals(1, predicates.size)
    }

    @Test
    fun `repeated real predicates should agree in either Boolean polarity`() {
        for (truth in listOf(false, true)) {
            val source = admitPredicates("(= a (> x 0.0))", "(= b (> x 0.0))", "(= a $truth)", "(= b ${!truth})")

            assertIs<OpenTheoryResult.Unsat>(source.solveSource())
        }
    }

    @Test
    fun `strict and closed real predicates should retain different boundary truth`() {
        for ((closed, strict) in listOf("<=" to "<", ">=" to ">")) {
            val source = admitPredicates("(= x 0.0)", "(= a ($closed x 0.0))", "(= b ($strict x 0.0))", "a", "(not b)")

            assertIs<OpenTheoryResult.Sat>(source.solveSource())
        }
    }

    @Test
    fun `opposite real comparison directions should retain different truth`() {
        val source = admitPredicates("(= x 1.0)", "(= a (< x 0.0))", "(= b (> x 0.0))", "(not a)", "b")

        assertIs<OpenTheoryResult.Sat>(source.solveSource())
    }

    @Test
    fun `integer and real predicate coordinates should retain separate namespaces`() {
        val source = admitSmt(
            """
                (declare-const n Int)
                (declare-const x Real)
                (declare-const a Bool)
                (declare-const b Bool)
                (assert (= n 0))
                (assert (= x 1.0))
                (assert (= a (< (to_real n) 0.5)))
                (assert (= b (< x 0.5)))
                (assert a)
                (assert (not b))
            """.trimIndent(),
        )

        assertIs<OpenTheoryResult.Sat>(source.solveSource())
    }

    @Test
    fun `nearby wide rational predicates should retain exact truth`() {
        val source = admitPredicates(
            "(= x 1.0)", "(= a (< x (/ 1152921504606846977.0 1152921504606846976.0)))", "(= b (< x 1.0))", "a",
            "(not b)",
        )

        assertIs<OpenTheoryResult.Sat>(source.solveSource())
    }

    @Test
    fun `shared real predicates should retain helper and local coordinate scopes`() {
        val source = admitSmt(
            """
                (declare-const x Real)
                (declare-const y Real)
                (declare-const a Bool)
                (declare-const b Bool)
                (define-fun positive () Bool (> x 0.0))
                (assert (= x 1.0))
                (assert (= y (- 1.0)))
                (assert (let ((x y)) (= a positive)))
                (assert (let ((x y)) (= b (> x 0.0))))
                (assert a)
                (assert (not b))
            """.trimIndent(),
        )

        assertIs<OpenTheoryResult.Sat>(source.solveSource())
    }

    @Test
    fun `wide real coefficients should retain original coordinates and exact witness values`() {
        val coefficient = "100000000000000000000000000000000000000000000000001"
        val source = admitSmt("(declare-const x Real) (assert (= (* $coefficient x) 1))")

        val point = source.satisfyingAssignment()
        assertEquals(
            BigFraction.of(BIG_ONE, parseBigInt(coefficient)),
            exactRational(point.realValue(0)),
        )
        assertEquals(1, source.model.numRealVars)
        assertEquals(1, source.model.factors.filterIsInstance<Linear>().size)
    }

    @Test
    fun `wide integer bindings should retain exact coefficients in real comparisons`() {
        val coefficient = "100000000000000000000000000000000000000000000000001"
        val source = admitAssertions("(= n 1)", "(let ((wide (* $coefficient n))) (= wide x))", ints = "n", reals = "x")

        val point = source.satisfyingAssignment()
        assertEquals(BigFraction.ofInteger(parseBigInt(coefficient)),
            exactRational(point.realValue(source.realVarNames.getValue("x"))))
        assertEquals(1, source.model.numRealVars)
    }

    @Test
    fun `wide reified strict comparisons should preserve an excluded boundary`() {
        val coefficient = "100000000000000000000000000000000000000000000000001"
        val source = admitAssertions(
            "(= (* $coefficient x) 1)", "(or (< (* $coefficient x) 0) (> (* $coefficient x) 1))", reals = "x",
        )

        assertIs<OpenTheoryResult.Unsat>(source.solveSource())
        assertEquals(1, source.model.numRealVars)
    }

    @Test
    fun `wide rational integer comparisons should preserve reified lattice truth`() {
        val numerator = "100000000000000000000000000000000000000000000000001"
        val denominator = "100000000000000000000000000000000000000000000000000"
        val source = admitSmt(
            "(declare-const n Int) (declare-const b Bool) (assert (= n 1)) " +
                "(assert (= b (< (/ (* $numerator (to_real n)) $denominator) 1))) (assert (not b))",
        )

        val point = source.satisfyingAssignment()
        assertEquals("1", point.intValue(source.intVarNames.getValue("n")))
        assertEquals(false, point.boolValue(source.boolVarNames.getValue("b")))
        assertEquals(0, source.model.numRealVars)
    }

    @Test
    fun `let bound real and boolean terms should keep their sorts inside relations`() {
        val source = admitSmt(
            """
            (declare-const x Real)
            (declare-const c Bool)
            (assert (= 0 (let ((a (+ x 1))) a)))
            (assert (= (let ((b (= x (- 1)))) b) c))
            (assert c)
            """.trimIndent(),
        )

        val point = source.satisfyingAssignment()
        assertEquals(0, source.model.numIntVars)
        assertEquals(
            BigFraction.MINUS_ONE,
            exactRational(point.realValue(source.realVarNames.getValue("x"))),
        )
        assertEquals(true, point.boolValue(source.boolVarNames.getValue("c")))
    }

    private fun admitPredicates(vararg assertions: String): SmtLibProblem = admitSmt(
        "(declare-const x Real) (declare-const a Bool) (declare-const b Bool)" +
            assertions.joinToString("") { " (assert $it)" },
    )
}
