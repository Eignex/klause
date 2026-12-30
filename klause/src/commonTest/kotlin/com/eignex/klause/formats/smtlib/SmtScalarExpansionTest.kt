package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertIs

class SmtScalarExpansionTest {
    @Test
    fun `a sort alias should stand for its sort`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "(define-sort R () Real) (declare-const x R) (define-fun f ((y R)) R (* 2 y)) " +
                "(assert (= (f x) 3)) (assert (= x 1))",
        )
    }

    @Test
    fun `a qualified name should mean the local that hides a definition`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "(define-fun c () Int 7) (assert (let ((c 5)) (= (as c Int) 7)))",
        )
    }

    @Test
    fun `a definition with the quoted name of a piece of syntax should be applied`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "(define-fun |let| ((n Int)) Int (+ n 1)) (declare-const x Int) " +
                "(assert (= (|let| x) 3)) (assert (distinct x 2))",
        )
    }

    @Test
    fun `an argument that a definition does not read should evaluate its logarithm`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "(define-fun first ((a Real) (b Real)) Real a) (assert (= (first 1.0 (log (- 1.0))) 1.0))",
        )
    }

    @Test
    fun `a local that its body does not read should evaluate its logarithm`() {
        assertSolves<OpenTheoryResult.Unsat>("(assert (let ((v (log (- 1.0)))) true))")
    }

    @Test
    fun `values that are used twice at each level should not double the script`() {
        val depth = 40
        val script = buildString {
            append("(define-sort B () Bool) (declare-const p B) (declare-const q B) (assert ")
            append("(let ((v0 (or p q))) ")
            for (level in 1..depth) append("(let ((v$level (and v${level - 1} v${level - 1}))) ")
            append("v$depth")
            repeat(depth + 2) { append(')') }
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 1_000_000L }, WorkMeter { work += it })

        val parsed = admitSmt(script, cancellation = control)

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `parameterized definitions forming a deep diamond should stay linear during scalar expansion`() {
        val depth = 26
        val script = buildString {
            appendLine("(define-sort B () Bool)")
            appendLine("(declare-const b B)")
            appendLine("(define-fun f0 ((x B)) B (not x))")
            for (i in 1..depth) appendLine("(define-fun f$i ((x B)) B (and (f${i - 1} x) (f${i - 1} x)))")
            appendLine("(assert (f$depth b))")
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 50_000L }, WorkMeter { work += it })

        val parsed = admitSmt(script, cancellation = control)

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `repeated calls with unused partial logarithm arguments should reject undefined domains`() {
        assertSolves<OpenTheoryResult.Unsat>(
            """
                (define-fun first ((a Real) (b Real)) Real a)
                (assert (= (first 1.0 (log (- 1.0))) (first 1.0 (log (- 1.0)))))
            """.trimIndent(),
        )
    }

    @Test
    fun `repeated guarded calls with unused partial logarithm arguments should stay satisfiable`() {
        assertSolves<OpenTheoryResult.Sat>(
            """
                (define-fun first ((a Real) (b Real)) Real a)
                (assert (ite false (= (first 1.0 (log (- 1.0))) (first 1.0 (log (- 1.0)))) true))
            """.trimIndent(),
        )
    }
}
