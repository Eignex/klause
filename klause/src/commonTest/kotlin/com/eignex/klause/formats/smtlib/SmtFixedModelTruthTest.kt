package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class SmtFixedModelTruthTest {
    private fun truth(
        source: String,
        assertion: String,
        constants: Map<String, SmtValue> = emptyMap(),
        tables: Map<String, SmtValue.Function> = emptyMap(),
        control: ExecutionControl = ExecutionControl.Never,
    ): Boolean? {
        val commands = SExprReader(source).readAll()
        val declarations = smtSessionScope(commands, ExecutionControl.Never).declarations
        val interpretation = declarations.mapNotNull { declaration ->
            constants[declaration.name]?.let { declaration to it }
        }
        val retained = SmtRetainedValues(tables, emptyMap(), null, control)
        val model = SmtFixedModel(commands, SmtSourceModel(interpretation), retained, control)
        return model.truth(SExprReader(assertion).readAll().single())
    }

    @Test
    fun `an assertion is true or false by the values of its constants`() {
        val constants = mapOf("x" to SmtValue.Integer("3"))

        val truths = listOf("(> x 2)", "(< x 2)").map { truth("(declare-const x Int)", it, constants) }

        assertEquals(listOf<Boolean?>(true, false), truths)
    }

    @Test
    fun `an assertion over a function without an interpretation has no truth`() {
        assertEquals(null, truth("(declare-fun f (Int) Int)", "(= (f 1) 1)"))
    }

    @Test
    fun `division by zero takes one value for equal dividends`() {
        val integers = listOf(SmtSort.Int, SmtSort.Int)
        val observed = listOf<SmtValue>(SmtValue.Integer("3"), SmtValue.Integer("0")) to SmtValue.Integer("7")
        val tables = mapOf("@operation:div" to SmtValue.Function(integers, listOf(observed), SmtValue.Integer("9")))
        val constants = mapOf("x" to SmtValue.Integer("3"))

        val truths = listOf("(= (div x 0) 7)", "(= (div (- 4 1) (- x 3)) 7)", "(= (div 4 0) 7)").map {
            truth("(declare-const x Int)", it, constants, tables)
        }

        assertEquals(listOf<Boolean?>(true, true, false), truths)
    }

    @Test
    fun `a selector of another constructor takes one value for equal arguments`() {
        val sort = SmtSort.Uninterpreted("Box")
        val empty = SmtValue.Application("none", emptyList())
        val tables = mapOf(
            smtSelectorInterpretationKey("value", sort, SmtSort.Int) to
                SmtValue.Function(listOf(sort), listOf(listOf(empty) to SmtValue.Integer("7")), SmtValue.Integer("9")),
        )
        val source = "(declare-datatype Box ((none) (some (value Int)))) (declare-const b Box)"

        val result = truth(source, "(and (= (value b) 7) (= (value none) 7))", mapOf("b" to empty), tables)

        assertEquals(true, result)
    }

    @Test
    fun `an inner binding ends with its body`() {
        assertEquals(true, truth("", "(let ((x 1)) (= (+ (let ((x 2)) x) x) 3))"))
    }

    @Test
    fun `a definition body reads the source instead of the bindings around its application`() {
        val source = "(declare-const y Int) (define-fun f ((a Int)) Int (+ a y))"

        val result = truth(source, "(let ((y 1)) (= (f y) 6))", mapOf("y" to SmtValue.Integer("5")))

        assertEquals(true, result)
    }

    @Test
    fun `a definition applied twice at every level is evaluated once per level`() {
        val levels = 40
        val source = buildString {
            append("(declare-const x Int) (define-fun f0 ((a Int)) Int a)")
            for (level in 1..levels) {
                append("(define-fun f$level ((a Int)) Int (+ (f${level - 1} a) (f${level - 1} a)))")
            }
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 100_000L }, WorkMeter { work += it })

        val result = truth(source, "(= (f$levels x) ${1L shl levels})", mapOf("x" to SmtValue.Integer("1")),
            control = control)

        assertEquals(true, result)
    }

    @Test
    fun `a deep chain of bindings is evaluated`() {
        val depth = 2_500
        val assertion = buildString {
            append("(let ((x 0)) ")
            repeat(depth) { append("(let ((x (+ x 1))) ") }
            append("(= x $depth)")
            repeat(depth + 1) { append(')') }
        }

        assertEquals(true, truth("", assertion))
    }

    @Test
    fun `an interrupted evaluation has no truth to report`() {
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 100L }, WorkMeter { work += it })
        val assertion = "(and ${"(= 1 1) ".repeat(100)})"

        assertFailsWith<CancellationException> { truth("", assertion, control = control) }
    }
}
