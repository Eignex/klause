package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.AttachedSourceFormula
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLiveSessionTest {
    private fun solveDeferred(script: String, params: TheoryParams = TheoryParams()): OpenTheoryResult {
        val session = assertIs<AttachedSourceFormula.Session>(admitSmt(script).source.formula).session
        return assertIs<OpenTheoryExecution.Satisfy>(session.solve(params, optimize = false, maximize = false)).result
    }

    @Test
    fun `unmetered deferred session should keep bounded watch polling active`() {
        val script = "(set-logic QF_UFIDL) (declare-fun f (Int) Int) " +
            "${pigeonScript(pigeons = 5, holes = 4)} (check-sat)"
        var unmeteredPolls = 0
        var meteredPolls = 0

        val unmetered = TheoryParams(cancellation = ExecutionControl { ++unmeteredPolls < 0 })
        val metered = TheoryParams(
            cancellation = ExecutionControl { ++meteredPolls < 0 },
            openWorkLimit = 1_000_000L,
        )

        assertIs<OpenTheoryResult.Unsat>(solveDeferred(script, unmetered))
        assertIs<OpenTheoryResult.Unsat>(solveDeferred(script, metered))
        assertTrue(unmeteredPolls < meteredPolls, "expected bounded polling ($unmeteredPolls < $meteredPolls)")
    }

    @Test
    fun `nonlinear logic deferred session should check full relaxation without registered products`() {
        val script = buildString {
            appendLine("(set-logic QF_UFNIRA) (declare-fun f (Int) Int) (declare-const x Int) (declare-const y Int)")
            appendLine("(declare-const d Bool) (assert (or (not d) (<= (- x y) 0))) (assert d)")
            repeat(6) { i ->
                appendLine("(declare-const u$i Bool)")
                appendLine("(assert (or (not u$i) (<= (+ x y) 0))) (assert (or (not u$i) (>= (+ (* 2 x) y) 1)))")
                appendLine("(assert (or u$i (<= (+ x y) 0))) (assert (or u$i (>= (+ (* 2 x) y) 1)))")
            }
            appendLine("(check-sat)")
        }

        assertIs<OpenTheoryResult.Unsat>(solveDeferred(script, TheoryParams(maxDecisions = 3L)))
    }

    @Test
    fun `nonlinear logic deferred session should still refine registered products`() {
        val script = "(set-logic QF_UFNIA) (declare-fun f (Int) Int) (declare-const x Int) " +
            "(assert (>= x 2)) (assert (<= (* x x) 3)) (check-sat)"

        assertIs<OpenTheoryResult.Unsat>(solveDeferred(script))
    }
}
