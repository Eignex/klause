package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

// Scripts with datatypes whose problem comes from the clauses and rows of an incremental session.
class SmtDatatypeExportTest {
    @Test
    fun `an enumeration should have no value but its constructors`() {
        assertUnsat("$COLOR (declare-const x Color) (assert (distinct x red green blue))")
    }

    @Test
    fun `a value should have one of its constructors`() {
        assertUnsat(
            "$SHAPE ${either("(not ((_ is dot) x))")} ${either("(not ((_ is circle) x))")} " +
                either("(not ((_ is square) x))"),
        )
    }

    @Test
    fun `values of different constructors should differ`() {
        assertUnsat("$SHAPE ${either("((_ is circle) x)")} ${either("((_ is square) y)")} ${either("(= x y)")}")
    }

    @Test
    fun `terms that the script makes equal should have equal fields`() {
        assertUnsat("$LIST (assert (= x (cons 1 y))) (assert (= x (cons i z))) (assert (distinct i 1))")
    }

    @Test
    fun `terms that are equal under a premise should have equal fields`() {
        assertUnsat("$LIST ${either("(= x y)")} (assert (= x (cons 1 z))) (assert (distinct (head y) 1))")
    }

    @Test
    fun `different values of one constructor should differ in a field`() {
        assertUnsat("$LIST $SAME_LISTS (assert (distinct x y))")
    }

    @Test
    fun `a chosen value should have the fields of its branch`() {
        assertUnsat("$LIST (assert (= (head (ite p (cons 1 x) (cons 2 y))) 3))")
    }

    @Test
    fun `lists should not hold each other`() {
        assertUnsat("$LIST ${either("(= x (cons 1 y))")} ${either("(= y (cons 2 x))")}")
    }

    @Test
    fun `values of two datatypes should not hold each other`() {
        assertUnsat(
            "(declare-datatypes ((A 0) (B 0)) (((a0) (a (toB B))) ((b0) (b (toA A))))) (declare-const p Bool) " +
                "(declare-const x A) (declare-const y B) ${either("(= x (a y))")} ${either("(= y (b x))")}",
        )
    }

    @Test
    fun `a selector should read one value from a constructor without fields`() {
        assertUnsat("$SHAPE ${either("(= x dot)")} ${either("(= y dot)")} (assert (distinct (side x) (side y)))")
    }

    @Test
    fun `a selector should read one value from equal values of another constructor`() {
        assertUnsat(
            "$SHAPE (assert ((_ is circle) x)) (assert ((_ is circle) y)) (assert (<= (radius x) (radius y))) " +
                "(assert (<= (radius y) (radius x))) (assert (distinct (side x) (side y)))",
        )
    }

    @Test
    fun `a record of two Booleans should have four values`() {
        val script = "(declare-datatype Pair ((pair (first Bool) (second Bool)))) (declare-const a Pair) " +
            "(declare-const b Pair) (declare-const c Pair) (declare-const d Pair) (declare-const e Pair)"

        assertIs<OpenTheoryResult.Sat>(export("$script (assert (distinct a b c d))").solveSource())
        assertUnsat("$script (assert (distinct a b c d e))")
    }

    @Test
    fun `equal indices should select equal datatype values`() {
        assertUnsat(
            "$LIST (declare-const m (Array Int List)) (declare-const j Int) (assert (and (<= i j) (<= j i))) " +
                "(assert (= (select m i) (cons 1 x))) (assert (= (select m j) (cons 2 y)))",
        )
    }

    @Test
    fun `equal values should hold arrays with equal elements`() {
        assertUnsat("$MEMORY ${either("(= x y)")} (assert (distinct (select (data x) true) (select (data y) true)))")
    }

    @Test
    fun `values that hold arrays with equal elements should be equal`() {
        assertUnsat(
            "$MEMORY (assert (distinct x y)) (assert (= (select (data x) true) (select (data y) true))) " +
                "(assert (= (select (data x) false) (select (data y) false)))",
        )
    }

    @Test
    fun `functions should map values with equal fields to equal results`() {
        assertUnsat("$LIST (declare-fun f (List) Int) $SAME_LISTS (assert (distinct (f x) (f y)))")
    }

    @Test
    fun `an array over an enumeration should have an index for each constructor`() {
        val constants = "(= ((as const (Array Color Int)) 0) " +
            "(store (store ((as const (Array Color Int)) 1) red 0) green 0))"

        assertUnsat("$COLOR (assert $constants)")
    }

    @Test
    fun `a constant array over a datatype of open size should be compared with no other`() {
        val script = "(declare-sort U 0) (declare-datatype Box ((box (content U)))) (declare-const x Box)"

        assertFailsWith<UnsupportedSmtException> {
            export("$script (assert (= ((as const (Array Box Int)) 0) (store ((as const (Array Box Int)) 1) x 0)))")
        }
    }

    @Test
    fun `a value should be read back with its fields`() {
        val parsed = export("$LIST (assert (= x (cons 4 y))) (assert (= (head y) 5)) (assert (= (tail y) nil)) $CONS_Y")

        assertEquals("(cons 4 (cons 5 nil))", parsed.modelValues().getValue("x").toSmtLib())
    }

    @Test
    fun `values that differ in a field of a free sort should be read back different`() {
        val parsed = export(
            "(declare-sort U 0) (declare-datatype Box ((box (content U)))) (declare-const x Box) " +
                "(declare-const y Box) (assert (distinct x y))",
        )

        val values = parsed.modelValues()

        assertTrue(values.getValue("x") != values.getValue("y"))
    }

    @Test
    fun `values that differ in a field of their own sort should be read back different`() {
        val parsed = export(
            "(declare-datatype Tree ((leaf) (node (left Tree) (right Tree)))) (declare-const x Tree) " +
                "(declare-const y Tree) (declare-const z Tree) (assert ((_ is node) x)) (assert ((_ is node) y)) " +
                "(assert (= (left x) (left y))) (assert (= z (node x y))) (assert (distinct x y))",
        )

        val values = parsed.modelValues()

        assertTrue(values.getValue("x") != values.getValue("y"))
    }

    @Test
    fun `values with equal irrational fields should be equal`() {
        assertUnsat("$BOXES (assert (> (content x) 0.0)) (assert (> (content y) 0.0)) (assert (distinct x y))")
    }

    @Test
    fun `values that differ in an irrational field should be read back different`() {
        val values = export("$BOXES (assert (distinct x y))").modelValues()

        assertTrue(values.getValue("x") != values.getValue("y"))
    }

    @Test
    fun `a witness that breaks an assertion over a datatype should be rejected`() {
        val parsed = export("$LIST $CONS_Y (assert (= (head y) 5))")
        val assignment = parsed.satisfyingAssignment()

        assertFailsWith<SmtSourceWitnessRejected> {
            parsed.reconstructModel(
                assignment::boolValue,
                { id -> assignment.intValue(id).let { if (it == "5") "6" else it } },
                assignment::realValue,
            )
        }
    }

    @Test
    fun `different values should need no comparison of a field with values enough`() {
        fun factors(field: String): Int = export(
            "(declare-datatype Box ((box (content $field)))) (declare-const x Box) (declare-const y Box) " +
                "(declare-const z Box) (assert (distinct x y z))",
        ).model.factors.size

        assertTrue(factors("Int") < factors("Bool"))
    }

    @Test
    fun `a field that only a match reads should not be compared across constructors`() {
        fun factors(first: String, second: String): Int =
            export("$SHAPE (assert (distinct $first $second))").model.factors.size
        fun matched(name: String): String = "(match $name (((square s) s) (other 0)))"
        fun selected(name: String): String = "(ite ((_ is square) $name) (side $name) 0)"

        assertTrue(factors(matched("x"), matched("y")) < factors(selected("x"), selected("y")))
    }

    @Test
    fun `values of a datatype whose fields share their sort should be counted in bounded work`() {
        val script = "${nestedPairs("(l0 Bool) (r0 Bool)")} (declare-const x D24) (declare-const y D24)"

        export("$script (assert (distinct x y))", boundedWork())
    }

    @Test
    fun `an index sort whose fields share their sort should be covered in bounded work`() {
        val lets = (1..24).joinToString(" ") { "(let ((v$it (d$it v${it - 1} v${it - 1})))" }
        val index = "(let ((v0 d0)) $lets v24${")".repeat(25)}"
        val constants = "(= ((as const (Array D24 Int)) 0) (store ((as const (Array D24 Int)) 1) $index 0))"

        export("${nestedPairs("")} (assert $constants)", boundedWork())
    }

    @Test
    fun `values with equal fields of a sort with arguments should be equal`() {
        assertUnsat(
            "(declare-sort F 1) (declare-datatype Box ((box (content (F Int))))) (declare-const x Box) " +
                "(declare-const y Box) (declare-const p Bool) ${either("(= (content x) (content y))")} " +
                "(assert (distinct x y))",
        )
    }

    @Test
    fun `equal values of a datatype that holds itself at further arguments should have equal fields`() {
        assertUnsat(
            "$NEST (declare-const a (Nest (Array Int Int))) (assert (= x (node 1 a))) ${either("(= x y)")} " +
                "(assert (distinct (value y) 1))",
        )
    }

    @Test
    fun `a value should not hold itself through one with further arguments`() {
        assertUnsat(
            "(declare-datatype Way (par (T) ((end) (way (on (Way (Array T T))) (back (Way Int)))))) " +
                "(declare-const x (Way Int)) (declare-const y (Way (Array Int Int))) (declare-const p Bool) " +
                "(declare-const z (Way (Array (Array Int Int) (Array Int Int)))) (declare-const w (Way Int)) " +
                "${either("(= x (way y w))")} ${either("(= y (way z x))")}",
        )
    }

    @Test
    fun `an open field with further arguments should be read back with a value`() {
        val parsed = export("$NEST (assert ((_ is node) x)) (assert (= (value x) 4))")

        assertEquals(
            "((as node (Nest Int)) 4 (as leaf (Nest (Array Int Int))))",
            parsed.modelValues().getValue("x").toSmtLib(),
        )
    }

    @Test
    fun `values that differ in a field with further arguments should be read back different`() {
        val parsed = export(
            "$NEST (assert ((_ is node) x)) (assert ((_ is node) y)) (assert (= (value x) (value y))) " +
                "(assert (distinct x y))",
        )

        val values = parsed.modelValues()

        assertTrue(values.getValue("x") != values.getValue("y"))
    }

    @Test
    fun `an integer field should count as a real`() {
        assertUnsat(
            "$LIST (declare-fun f (Real) Real) (assert (= x (cons 2 y))) (assert (distinct (f (head x)) (f 2.0)))",
        )
    }

    private fun assertUnsat(script: String) {
        assertIs<OpenTheoryResult.Unsat>(export(script).solveSource())
    }

    // A formula that holds in every model, which only the solver finds.
    private fun either(formula: String): String = "(assert (or p $formula)) (assert (or (not p) $formula))"

    private fun SmtLibProblem.modelValues(): Map<String, SmtValue> =
        reconstructModel(satisfyingAssignment()).values.associate { it.first.name to it.second }

    // Fails when the script would be reduced over its source terms instead.
    private fun export(
        script: String,
        control: ExecutionControl = ExecutionControl.Never,
    ): SmtLibProblem = assertNotNull(
        exportSmtBitVectors(
            captureSmtSource(SExprReader(script).readAll(), control),
            ProblemSettings(),
            control,
            smtLibSemantics.resolve(),
        ),
        script,
    )

    // Datatypes of which each but the first holds two values of the one before.
    private fun nestedPairs(fields: String): String = "(declare-datatype D0 ((d0 $fields))) " +
        (1..24).joinToString(" ") { "(declare-datatype D$it ((d$it (l$it D${it - 1}) (r$it D${it - 1}))))" }

    private fun boundedWork(): ExecutionControl {
        var work = 0L
        return ExecutionControl(Cancellation { work >= 100_000L }, WorkMeter { work += it })
    }

    private companion object {
        const val COLOR = "(declare-datatype Color ((red) (green) (blue)))"
        const val SHAPE = "(declare-datatype Shape ((dot) (circle (radius Int)) (square (side Int)))) " +
            "(declare-const x Shape) (declare-const y Shape) (declare-const p Bool)"
        const val LIST = "(declare-datatype List ((nil) (cons (head Int) (tail List)))) (declare-const x List) " +
            "(declare-const y List) (declare-const z List) (declare-const i Int) (declare-const p Bool)"
        const val BOXES = "(declare-datatype Box ((box (content Real)))) (declare-const x Box) " +
            "(declare-const y Box) (assert (= (* (content x) (content x)) 2.0)) " +
            "(assert (= (* (content y) (content y) (content y) (content y)) 4.0))"
        const val MEMORY = "(declare-datatype Memory ((memory (data (Array Bool Int))))) (declare-const x Memory) " +
            "(declare-const y Memory) (declare-const p Bool)"
        const val NEST = "(declare-datatype Nest (par (T) ((leaf) (node (value T) (inner (Nest (Array T T))))))) " +
            "(declare-const x (Nest Int)) (declare-const y (Nest Int)) (declare-const p Bool)"
        const val CONS_Y = "(assert ((_ is cons) y))"

        // The solver has to find that the two have equal fields.
        const val SAME_LISTS = "(assert ((_ is cons) x)) $CONS_Y (assert (<= (head x) (head y))) " +
            "(assert (<= (head y) (head x))) (assert (= (tail x) (tail y)))"
    }
}
