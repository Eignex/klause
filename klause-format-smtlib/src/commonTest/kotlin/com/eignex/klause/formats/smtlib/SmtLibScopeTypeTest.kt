package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SmtLibScopeTypeTest {
    @Test
    fun `single let bindings preserve enclosing and shadowed lexical types`() {
        val expressions = listOf(
            "(let ((x true) (outer 1)) (let ((|x| 2)) (let ((y x)) (+ y outer))))" to SmtSort.Int,
            "(let ((x true)) (let ((x 2) (y x)) (ite y x 0)))" to SmtSort.Int,
            "(let ((x 1)) (let ((x (= x 1))) x))" to SmtSort.Bool,
            "(let ((x 1)) (let ((x (let ((y (+ x 1))) y))) (= x 2)))" to SmtSort.Bool,
        )

        for ((expression, expected) in expressions) {
            val scope = SmtLibScope(ExecutionControl.Never)

            val actual = scope.termSort(SExprReader(expression).readAll().single())

            assertEquals(expected, actual)
        }
    }

    @Test
    fun `deep let chains should typecheck linearly without quadratic scope walks`() {
        val depth = 400
        val expr = buildString {
            append("(let ((x0 true)) ")
            for (i in 1..depth) {
                append("(let ((x$i (and x0 x${i - 1}))) ")
            }
            append("x$depth")
            repeat(depth + 1) { append(')') }
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 20_000L }, WorkMeter { work += it })
        val scope = SmtLibScope(control)

        val sort = scope.termSort(SExprReader(expr).readAll().single())

        assertEquals(SmtSort.Bool, sort)
        assertTrue(work < 20_000L)
    }
}
