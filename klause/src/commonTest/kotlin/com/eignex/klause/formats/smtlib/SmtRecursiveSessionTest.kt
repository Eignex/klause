package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class SmtRecursiveSessionTest {
    @Test
    fun `inconsistent recursive equations have a sound finite refutation`() {
        val source = "(define-fun-rec f ((x Int)) Int (+ 1 (f x))) (check-sat)"

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("unsat", result.status)
    }

    @Test
    fun `an inconsistent recursive call in the first let binding is refuted`() {
        val source = """
            (define-fun-rec f ((n Int)) Bool
                (let ((x (f 0))) (ite (= n 0) (not x) true)))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("unsat", result.status)
    }

    @Test
    fun `an inconsistent recursive call in the first match case is refuted`() {
        val source = """
            (declare-datatype D ((a) (b)))
            (define-fun-rec f ((n Int) (d D)) Bool
                (match d ((a (not (f 0 a))) (b true))))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("unsat", result.status)
    }

    @Test
    fun `recursive matches retain parametric nullary constructor ranks`() {
        val source = """
            (declare-datatype Option (par (T) ((none) (some (value T)))))
            (define-fun-rec f ((n Int) (d (Option Int))) Bool
                (match d ((none (not (f 0 (as none (Option Int))))) ((some x) true))))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("unsat", result.status)
    }

    @Test
    fun `nested match bindings and annotations preserve recursive call arguments`() {
        val source = """
            (declare-datatype D ((a) (box (value Int))))
            (define-fun-rec f ((n Int) (d D)) Bool
                (let ((saved d))
                    (match saved ((a true) ((box n)
                        (! (let ((answer (f n (box n)))) (not answer)) :weight 1))))))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("unsat", result.status)
    }

    @Test
    fun `a universally decreasing recursive definition has a total checked witness`() {
        val source = """
            (define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 1 (f (- x 1)))))
            (assert (= (f 1) 1))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve, candidateLimit = 0)

        assertEquals("sat", result.status)
        assertEquals("2", result.model?.evaluate(SExprReader("(f 2)").readAll().single()))
    }

    @Test
    fun `a nonterminating equation can admit a certified total interpretation`() {
        val source = "(define-fun-rec f ((x Int)) Int (f x)) (assert (= (f 3) 7)) (check-sat)"

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("sat", result.status)
        assertEquals("7", result.model?.evaluate(SExprReader("(f 3)").readAll().single()))
    }

    @Test
    fun `a terminating recursive definition is left to the source that determines it`() {
        val source = """
            (declare-const y Int)
            (define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 1 (f (- x 1)))))
            (assert (= (f 1) y))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve, candidateLimit = 0)

        assertEquals("((define-fun y () Int 1))", result.model?.render())
    }

    @Test
    fun `a chosen recursive interpretation is rendered after the helpers it uses`() {
        val source = """
            (define-const seven Int 7)
            (define-const unused Int 8)
            (define-fun-rec f ((x Int)) Int (ite (= (f x) seven) (f x) seven))
            (assert (= (f 3) 7))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("((define-fun seven () Int 7) (define-fun f ((x Int)) Int seven))", result.model?.render())
    }

    @Test
    fun `an undecidable interpretation should not keep the next one from being tried`() {
        val source = "(define-fun-rec f ((x Int)) Int (f x)) (assert (= (f 3) 1)) (check-sat)"
        val commands = SExprReader(source).readAll().map { it as SExpr.SList }

        val result = solveSmtRecursiveCommands(commands, { snapshot ->
            val text = snapshot.commands.joinToString("\n") { it.smtText() }
            if ("(define-fun f ((x Int)) Int 1)" in text) solve(text) else checkNotNull(snapshot.spendShare())
        }, ExecutionControl.Never)

        assertEquals("sat", result.status)
        assertEquals("1", result.model?.evaluate(SExprReader("(f 3)").readAll().single()))
    }

    @Test
    fun `an interpretation left open by its share should be solved again under a larger one`() {
        val source = "(define-fun-rec f ((x Int)) Int (f x)) (assert (= (f 3) 1)) (check-sat)"
        val commands = SExprReader(source).readAll().map { it as SExpr.SList }

        val result = solveSmtRecursiveCommands(commands, { snapshot ->
            val text = snapshot.commands.joinToString("\n") { it.smtText() }
            snapshot.spendShare(required = 1000L) ?: solve(text)
        }, ExecutionControl.Never)

        assertEquals("sat", result.status)
    }

    @Test
    fun `recursive match catch all binders shadow parameters even when matching another datatype constructor`() {
        val source = """
            (declare-datatype A ((a1) (a2)))
            (declare-datatype B ((b)))
            (define-fun-rec f ((b A)) A (match a1 ((b b))))
            (assert (= (f a2) a1))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("sat", result.status)
    }

    @Test
    fun `recursive match substitution avoids renaming catch all variables to declared constructors`() {
        val source = """
            (declare-datatype A ((a) (klause-recursive-bound-0)))
            (define-fun-rec f ((x A)) A (match a ((y y))))
            (assert (= (f a) a))
            (check-sat)
        """.trimIndent()

        val result = solveSmtRecursiveSession(source, ::solve)

        assertEquals("sat", result.status)
    }

    @Test
    fun `recursive substitution resolves qualified parameter references`() {
        val source = """
            (define-fun-rec sum ((x Int)) Int (ite (<= x 0) 0 (+ (as x Int) (sum (- x 1)))))
            (assert (= (sum 3) 6))
            (check-sat)
        """.trimIndent()

        assertEquals("sat", solveSmtRecursiveSession(source, ::solve).status)
    }

    @Test
    fun `recursive substitution resolves qualified let bindings`() {
        for ((rhs, expected) in listOf(5 to "sat", 7 to "unsat")) {
            val source = """
                (declare-const c Int)
                (define-fun-rec id ((x Int)) Int (ite (<= x 0) 0 (id (- x 1))))
                (assert (= (id 1) 0))
                (assert (let ((c 5)) (= (as c Int) $rhs)))
                (assert (= c 7))
                (check-sat)
            """.trimIndent()

            assertEquals(expected, solveSmtRecursiveSession(source, ::solve).status)
        }
    }

    // Stands in for a solve that needs [required] nodes, or never ends on its own.
    private fun SmtSessionSnapshot.spendShare(required: Long = Long.MAX_VALUE): SmtSessionResult? {
        val budget = requireNotNull(nodeBudget(null))
        while (budget.spent < required) {
            if (budget.exhausted()) return SmtSessionResult("unknown")
            budget.spend()
        }
        return null
    }

    private fun solve(source: String): SmtSessionResult {
        val parsed = admitSmt(source)
        return when (val result = parsed.solveSource()) {
            is OpenTheoryResult.Sat -> SmtSessionResult("sat", parsed.reconstructSessionModel(result.assignment))
            is OpenTheoryResult.Unsat -> SmtSessionResult("unsat")
            is OpenTheoryResult.Unknown -> SmtSessionResult("unknown")
        }
    }
}
