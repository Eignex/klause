package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SmtWordsTest {
    @Test
    fun `every word operator should agree with its value`() {
        val examples = listOf(
            "(bvnot #b1010)" to "#b0101",
            "(bvneg #b1010)" to "#b0110",
            "(bvand #b1010 #b1100 #b1111)" to "#b1000",
            "(bvor #b1010 #b1100 #b0001)" to "#b1111",
            "(bvxor #b1010 #b1100)" to "#b0110",
            "(bvxor #b1010 #b1100 #b0011)" to "#b0101",
            "(bvnand #b1010 #b1100)" to "#b0111",
            "(bvnor #b1010 #b1100)" to "#b0001",
            "(bvxnor #b1010 #b1100)" to "#b1001",
            "(bvadd #b1010 #b1100 #b0001)" to "#b0111",
            "(bvsub #b1010 #b1100)" to "#b1110",
            "(bvmul #b1010 #b1100 #b0011)" to "#b1000",
            "(bvudiv #b1010 #b0011)" to "#b0011",
            "(bvurem #b1010 #b0011)" to "#b0001",
            "(bvsdiv #b1010 #b0011)" to "#b1110",
            "(bvsrem #b1010 #b0100)" to "#b1110",
            "(bvsmod #b1010 #b0100)" to "#b0010",
            "(bvshl #b1010 #b0001)" to "#b0100",
            "(bvlshr #b1010 #b0001)" to "#b0101",
            "(bvashr #b1010 #b0001)" to "#b1101",
            "(bvcomp #b1010 #b1010)" to "#b1",
            "(concat #b1010 #b1100)" to "#xac",
            "((_ extract 2 1) #b1010)" to "#b01",
            "((_ zero_extend 2) #b1010)" to "#b001010",
            "((_ sign_extend 2) #b1010)" to "#b111010",
            "((_ repeat 2) #b10)" to "#b1010",
            "((_ rotate_left 1) #b1010)" to "#b0101",
            "((_ rotate_right 100000000000000000001) #b1010)" to "#b0101",
            "(ite true #b1010 #b1100)" to "#b1010",
        )
        val source = examples.joinToString("\n") { (expression, value) -> "(assert (= $expression $value))" }

        val parsed = admitSmt(source)

        assertTrue(parsed.modelValues().isEmpty())
    }

    @Test
    fun `word predicates should be truth values`() {
        val predicates = listOf(
            "(bvult #b0011 #b1010)", "(bvule #b0011 #b0011)", "(bvugt #b1010 #b0011)", "(bvuge #b0011 #b0011)",
            "(bvslt #b1010 #b0011)", "(bvsle #b1010 #b1010)", "(bvsgt #b0011 #b1010)", "(bvsge #b1010 #b1010)",
            "(bvnego #b1000)", "(bvuaddo #b1111 #b0001)", "(bvsaddo #b0111 #b0001)",
            "(bvumulo #b1000 #b0010)", "(bvsmulo #b0100 #b0010)", "(distinct #b0000 #b0001 #b0010)",
            "(bvusubo #b0000 #b0001)", "(bvssubo #b1000 #b0001)", "(bvsdivo #b1000 #b1111)",
        )
        val parsed = admitSmt(predicates.joinToString("\n") { "(assert $it)" })

        assertTrue(parsed.modelValues().isEmpty())
    }

    @Test
    fun `a predicate over open words should hold for its model`() {
        val parsed = admitSmt(
            "(declare-const x (_ BitVec 4)) (declare-const p Bool) " +
                "(assert (= p (bvult x #b0010))) (assert p) (assert (distinct x #b0000))",
        )

        assertEquals(SmtValue.BitVector("0001"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `integer conversions should preserve negative modular input and signed output`() {
        val parsed = admitSmt(
            "(declare-const x Int) (declare-const w (_ BitVec 4)) (assert (= x (- 7))) " +
                "(assert (= ((_ int_to_bv 4) x) w)) " +
                "(assert (= (ubv_to_int w) 9)) (assert (= (sbv_to_int w) (- 7))) " +
                "(assert (= (ubv_to_int #b1001) 9)) (assert (= (sbv_to_int #b1001) (- 7)))",
        )

        assertEquals(SmtValue.BitVector("1001"), parsed.modelValues().getValue("w"))
    }

    @Test
    fun `helpers and parallel lets should retain lexical bitvector bindings`() {
        val parsed = admitSmt(
            "(declare-const x (_ BitVec 4)) (assert (= x #b0001)) " +
                "(define-fun f ((a (_ BitVec 4))) (_ BitVec 4) (bvadd x a)) " +
                "(assert (let ((x #b1000) (a x)) (= (f a) #b0010)))",
        )

        assertEquals(SmtValue.BitVector("0001"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `a wide product with a constant should keep its value in either order`() {
        val parsed = admitSmt(
            "(declare-const x (_ BitVec 64)) (assert (= x (_ bv7 64))) " +
                "(assert (= (bvmul x (_ bv5 64)) (_ bv35 64))) (assert (= (bvmul (_ bv5 64) x) (_ bv35 64)))",
        )

        assertEquals(SmtValue.BitVector("0".repeat(61) + "111"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `truth values that are used twice at each level should not double the script`() {
        val depth = 26
        val source = buildString {
            appendLine("(declare-const x (_ BitVec 4))")
            appendLine("(declare-const p Bool)")
            appendLine("(define-fun d0 () Bool (or p (= x #b0001)))")
            for (i in 1..depth) appendLine("(define-fun d$i () Bool (and d${i - 1} d${i - 1}))")
            append("(assert ")
            for (i in 0 until depth) {
                val rhs = if (i == 0) "(or p (= x #b0001))" else "(and v${i - 1} v${i - 1})"
                append("(let ((v$i $rhs)) ")
            }
            append("(and v${depth - 1} d$depth (= x #b0001))")
            repeat(depth) { append(')') }
            appendLine(")")
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 1_000_000L }, WorkMeter { work += it })

        val parsed = admitSmt(source, cancellation = control)

        assertEquals(SmtValue.BitVector("0001"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `a repeated conjunction should reuse one auxiliary variable`() = assertRepetitionAddsNoVariable("(and p q)")

    @Test
    fun `a repeated disjunction should reuse one auxiliary variable`() = assertRepetitionAddsNoVariable("(or p q)")

    @Test
    fun `a repeated exclusive disjunction should reuse one auxiliary variable`() =
        assertRepetitionAddsNoVariable("(xor p q)")

    @Test
    fun `a repeated conditional should reuse one auxiliary variable`() = assertRepetitionAddsNoVariable("(ite p q r)")

    private fun assertRepetitionAddsNoVariable(condition: String) {
        val declarations = "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool) " +
            "(declare-const w (_ BitVec 1)) "
        val selection = "(assert (= w (ite $condition #b1 #b0))) "

        val once = admitSmt(declarations + selection)
        val repeated = admitSmt(declarations + selection.repeat(30))

        assertEquals(once.model.numBoolVars, repeated.model.numBoolVars)
    }

    @Test
    fun `wide indexed bitvector numerals decode in LSB order`() {
        val width = 257
        val value = (BIG_ONE shl 256) + (BIG_ONE shl 64) + BIG_ONE
        val expectedBits = CharArray(width) { idx ->
            val bit = width - 1 - idx
            if (bit == 0 || bit == 64 || bit == 256) '1' else '0'
        }.concatToString()
        val source = "(declare-const x (_ BitVec $width)) (assert (= x (_ bv$value $width)))"

        val parsed = admitSmt(source)

        assertEquals(SmtValue.BitVector(expectedBits), parsed.modelValues().getValue("x"))
    }

    // Solves for the source constants. Reconstruction evaluates every assertion on them.
    private fun SmtLibProblem.modelValues(): Map<String, SmtValue> =
        reconstructModel(satisfyingAssignment()).values.associate { it.first.name to it.second }
}
