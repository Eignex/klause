package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLibScopeTest {
    @Test
    fun `a bounded integer source rejects a second objective`() {
        val source = "(declare-const x Int) (assert (<= 0 x 2)) (minimize x) (maximize x) (check-sat)"

        assertFailsWith<UnsupportedSmtException> { admitSmt(source) }
        admitSmt(source.replace("(maximize x) ", ""))
    }

    @Test
    fun `source declarations cannot use reserved solver names`() {
        for (name in listOf("@value", ".private", "|@quoted|", "|.quoted|")) {
            assertFailsWith<UnsupportedSmtException> { admitSmt("(declare-const $name Int)") }
        }
    }

    @Test
    fun `declarations and local binders cannot shadow theory functions`() {
        val cases = listOf(
            "(declare-fun + (Int Int) Int)",
            "(define-fun not ((x Bool)) Bool x)",
            "(define-fun f ((and Bool)) Bool and)",
            "(assert (let ((true false)) true))",
            "(assert (let ((+ 1)) (= + 1)))",
        )

        for (text in cases) assertFailsWith<UnsupportedSmtException> { admitSmt(text) }
    }

    @Test
    fun `single let bindings require a symbol and exactly one value`() {
        for (binding in listOf("x", "(x)", "(x true false)", "((x) true)", "(0 true)")) {
            assertFailsWith<UnsupportedSmtException> { admitSmt("(assert (let ($binding) true))") }
        }
    }

    @Test
    fun `unused helper bodies should enforce the declared argument sorts of called helpers`() {
        val source = "(define-fun accepts ((n Int)) Bool true) " +
            "(define-fun invalid () Bool (accepts false)) (assert true)"

        assertFailsWith<UnsupportedSmtException> { admitSmt(source) }
    }

    @Test
    fun `nonlinear helper applications should preserve original finite source values`() {
        for (body in listOf("(* v v)", "(^ v 2)")) {
            val source = admitSmt("(set-logic QF_NIA) (declare-const n Int) " +
                "(define-fun square ((v Int)) Int $body) (assert (<= 1 n 2)) (assert (= (square n) 4))")

            val result = source.solveSource()

            assertEquals("2", assertIs<OpenTheoryResult.Sat>(result).assignment
                .intValue(source.intVarNames.getValue("n")))
        }
    }

    @Test
    fun `unrestricted integer declarations beside retained real products should reach shared setup`() {
        val source = admitSmt("(declare-const unused Int) (declare-const x Real) " +
            "(assert (= (* x x) 1)) (assert (= x 1))")
        val invocation = prepareSource(source.source)

        val result = source.solveSource()

        assertEquals(SourceExecutionKind.NONLINEAR_INTEGER, invocation.executionKind)
        assertEquals("1", assertIs<OpenTheoryResult.Sat>(result).assignment
            .realValue(source.realVarNames.getValue("x")))
    }

    @Test
    fun `declared signed integer symbols should retain their values in real contexts`() {
        val source = admitSmt("(declare-const -1 Int) (assert (= -1 2)) (assert (= (to_real -1) 2.0))")

        val result = source.solveSource()

        assertEquals("2", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(source.intVarNames.getValue("-1")))
    }

    @Test
    fun `declared signed decimal symbols should retain their integer sorts in helper arguments`() {
        val source = admitSmt("(declare-const -1.5 Int) (define-fun accepts ((n Int)) Bool (= n 3)) " +
            "(assert (accepts -1.5))")

        val result = source.solveSource()

        assertEquals("3", assertIs<OpenTheoryResult.Sat>(result).assignment
            .intValue(source.intVarNames.getValue("-1.5")))
    }

    @Test
    fun `quoted and bare signed symbol references should share their declared identity`() {
        val source = admitSmt("(declare-const |-1| Int) (assert (= -1 2)) (assert (= |-1| 2))")

        val result = source.solveSource()

        assertEquals(mapOf("|-1|" to 0), source.intVarNames)
        assertEquals("2", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(0))
    }

    @Test
    fun `quoted numeral symbols should remain separate from numeral literals`() {
        val source = admitSmt("(declare-const |0| Int) (assert (= |0| 2)) (assert (= 0 0))")

        val result = source.solveSource()

        assertEquals(mapOf("|0|" to 0), source.intVarNames)
        assertEquals("2", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(0))
    }

    @Test
    fun `linear sources should enforce the same nonincremental query boundary`() {
        for (suffix in listOf("(assert false)", "(check-sat)", "(declare-const later Int)")) {
            val source = "(declare-const x Int) (assert (= x 1)) (check-sat) $suffix"

            assertFailsWith<UnsupportedSmtException> { admitSmt(source) }
        }
    }

    @Test
    fun `native Boolean admission should accept a logic whose source operators are supported`() {
        val source = SmtLibPolynomial.parse("(set-logic QF_UF) (declare-const b Bool) (assert b)")

        assertEquals(mapOf("b" to 0), source.boolVarNames)
    }

    @Test
    fun `logic scoping allows declaring function names from absent theories`() {
        val uf = admitSmt("(set-logic QF_UF) (declare-const select Bool) (assert select) (assert (not select))")
        assertIs<OpenTheoryResult.Unsat>(uf.solveSource())

        val ufdt = admitSmt(
            "(set-logic QF_UFDT) (declare-datatype D ((d))) " +
                "(declare-const select Bool) (assert select) (assert (not select))",
        )
        assertIs<OpenTheoryResult.Unsat>(ufdt.solveSource())

        val lia = admitSmt(
            "(set-logic QF_LIA) (declare-const select Int) (declare-const bvadd Int) " +
                "(assert (= select 1)) (assert (= bvadd 2))",
        )
        assertIs<OpenTheoryResult.Sat>(lia.solveSource())

        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(set-logic QF_AX) (declare-const select Bool) (assert select)")
        }
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(set-logic QF_UF) (declare-const and Bool) (assert and)")
        }
    }

    @Test
    fun `qualified identifier inside let shadows declared constant during direct solving`() {
        for ((rhs, expectSat) in listOf(5 to true, 7 to false)) {
            val script = """
                (set-logic QF_LIA)
                (declare-const c Int)
                (assert (let ((c 5)) (= (as c Int) $rhs)))
                (assert (= c 7))
                (check-sat)
            """.trimIndent()

            val problem = admitSmt(script)
            val result = problem.solveSource()

            if (expectSat) {
                val sat = assertIs<OpenTheoryResult.Sat>(result)
                assertEquals("7", sat.assignment.intValue(problem.intVarNames.getValue("c")))
            } else {
                assertIs<OpenTheoryResult.Unsat>(result)
            }
        }
    }

    @Test
    fun `qualified identifier inside let shadows declared constant during incremental sessions`() {
        for ((rhs, expected) in listOf(5 to "sat", 7 to "unsat")) {
            val script = """
                (set-logic QF_LIA)
                (declare-const c Int)
                (assert (let ((c 5)) (= (as c Int) $rhs)))
                (assert (= c 7))
                (check-sat)
            """.trimIndent()
            val replies = ArrayList<String>()

            SmtLibSession.forIncremental(
                fallbackSolve = { error("unexpected fallback") },
                respond = replies::add,
            ).use { it.execute(SExprReader(script)) }

            assertEquals(listOf(expected), replies)
        }
    }

    @Test
    fun `qualified identifier resolves let binding without a global declaration`() {
        val localOnly = admitSmt("(set-logic QF_LIA) (assert (let ((c 5)) (= (as c Int) 5)))")

        assertIs<OpenTheoryResult.Sat>(localOnly.solveSource())
    }

    @Test
    fun `qualified identifier rejects mismatched local let sort`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(set-logic QF_LIA) (declare-const c Int) (assert (let ((c true)) (= (as c Int) 5)))")
        }
    }

    @Test
    fun `qualified identifier rejects unquoted numeral even when quoted symbol is let bound`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(set-logic QF_LIA) (assert (let ((|1| 5)) (= (as 1 Int) 5)))")
        }
    }
}
