package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class SmtRecursiveSessionCommandsTest {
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

    // Stands in for a solve that needs [required] nodes, or never ends on its own.
    private fun SmtSessionSnapshot.spendShare(required: Long = Long.MAX_VALUE): SmtSessionResult? {
        val budget = requireNotNull(nodeBudget(null))
        while (budget.spent < required) {
            if (budget.exhausted()) return SmtSessionResult("unknown")
            budget.spend()
        }
        return null
    }

    private fun solve(text: String): SmtSessionResult {
        var result: SmtSessionResult? = null
        SmtLibSession.forSnapshots(
            handoffLimits = SmtProbeLimits.Handoff,
            solve = { snapshot ->
                if (snapshot.isIncremental) solveIncrementalSnapshot(snapshot).also { result = it }
                else error("snapshot fallback must not run for $text")
            },
            respond = {},
            persistent = true,
        ).use { it.execute(SExprReader(text)) }
        return requireNotNull(result)
    }
}
