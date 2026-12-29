package com.eignex.klause.formats.smtlib

import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtWordEliminationTest {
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

        val parsed = lower(source)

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
        val parsed = lower(predicates.joinToString("\n") { "(assert $it)" })

        assertTrue(parsed.modelValues().isEmpty())
    }

    @Test
    fun `a predicate over open words should hold for its model`() {
        val parsed = lower(
            "(declare-const x (_ BitVec 4)) (declare-const p Bool) " +
                "(assert (= p (bvult x #b0010))) (assert p) (assert (distinct x #b0000))",
        )

        assertEquals(SmtValue.BitVector("0001"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `integer conversions should preserve negative modular input and signed output`() {
        val parsed = lower(
            "(declare-const x Int) (declare-const w (_ BitVec 4)) (assert (= x (- 7))) " +
                "(assert (= ((_ int_to_bv 4) x) w)) " +
                "(assert (= (ubv_to_int w) 9)) (assert (= (sbv_to_int w) (- 7))) " +
                "(assert (= (ubv_to_int #b1001) 9)) (assert (= (sbv_to_int #b1001) (- 7)))",
        )

        assertEquals(SmtValue.BitVector("1001"), parsed.modelValues().getValue("w"))
    }

    @Test
    fun `an assertion should reject a model with a flipped bit`() {
        val parsed = lower(
            "(declare-const x (_ BitVec 2)) (assert (= x #b01)) (assert (= (bvadd x #b01) #b10))",
        )
        val assignment = parsed.satisfyingAssignment()
        val word = assertIs<SmtReconstruction.Bits>(parsed.sourceBindings.single().reconstruction)
        val flipped = parsed.encodingBoolVarNames.getValue(word.names.first())

        assertFailsWith<SmtSourceWitnessRejected> {
            parsed.reconstructModel(
                { assignment.boolValue(it) != (it == flipped) },
                { assignment.intValue(it) },
                { error("no real") },
            )
        }
    }

    @Test
    fun `helpers and parallel lets should retain lexical bitvector bindings`() {
        val parsed = lower(
            "(declare-const x (_ BitVec 4)) (assert (= x #b0001)) " +
                "(define-fun f ((a (_ BitVec 4))) (_ BitVec 4) (bvadd x a)) " +
                "(assert (let ((x #b1000) (a x)) (= (f a) #b0010)))",
        )

        assertEquals(SmtValue.BitVector("0001"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `wide sparse multiplication should reduce within a bounded work budget`() {
        val source = "(declare-const x (_ BitVec 64)) " +
            "(assert (= x (_ bv7 64))) " +
            "(assert (= (bvmul x (_ bv5 64)) (_ bv35 64))) " +
            "(assert (= (bvmul (_ bv5 64) x) (_ bv35 64)))"
        var work = 0L
        val meter = WorkMeter { work += it }
        eliminateSmtWords(capture(source), ExecutionControl(Cancellation { work >= 8_000 }, meter))

        val parsed = lower(source)

        assertEquals(SmtValue.BitVector("0".repeat(61) + "111"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `deep nullary definitions and shared scalar lets should stay linear in bitvector lowering`() {
        val depth = 26
        val source = buildString {
            appendLine("(declare-const x (_ BitVec 4))")
            appendLine("(declare-const p Bool)")
            appendLine("(define-fun d0 () Bool (or p (= x #b0001)))")
            for (i in 1..depth) appendLine("(define-fun d$i () Bool (and d${i - 1} d${i - 1}))")
            append("(assert ")
            for (i in 0 until depth) {
                val rhs = if (i == 0) "(or p (= x #b0001))" else "(and v$i v$i)".replace("v$i", "v${i - 1}")
                append("(let ((v$i $rhs)) ")
            }
            append("(and v${depth - 1} d$depth (= x #b0001))")
            repeat(depth) { append(')') }
            appendLine(")")
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 60_000L }, WorkMeter { work += it })

        val parsed = lower(source, control)

        assertTrue(work < 60_000L)
        assertEquals(SmtValue.BitVector("0001"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `repeated scalar observations in bitvector conditionals should reuse one auxiliary variable`() {
        val cond = "(and p q)"
        val source = buildString {
            appendLine("(declare-const p Bool)")
            appendLine("(declare-const q Bool)")
            appendLine("(declare-const x (_ BitVec 4))")
            appendLine("(declare-const y (_ BitVec 4))")
            repeat(30) { i ->
                val v = (i % 16).toString(2).padStart(4, '0')
                appendLine("(assert (= (ite $cond x y) (ite $cond x #b$v)))")
            }
            appendLine("(assert p) (assert q) (assert (= x #b0101))")
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 40_000L }, WorkMeter { work += it })

        val parsed = lower(source, control)

        assertTrue(work < 40_000L)
        assertEquals(SmtValue.BitVector("0101"), parsed.modelValues().getValue("x"))
    }

    @Test
    fun `a repeated condition of words should reuse one auxiliary variable`() {
        val declarations = "(declare-const p Bool) (declare-const q Bool) (declare-const w (_ BitVec 1)) "
        val selection = "(assert (= w (ite (and p q) #b1 #b0))) "

        val once = lower(declarations + selection)
        val repeated = lower(declarations + selection.repeat(30))

        assertEquals(once.model.numBoolVars, repeated.model.numBoolVars)
    }

    @Test
    fun `wide indexed bitvector numerals decode in LSB order when words are eliminated`() {
        val width = 257
        val value = (BIG_ONE shl 256) + (BIG_ONE shl 64) + BIG_ONE
        val expectedBits = CharArray(width) { idx ->
            val bit = width - 1 - idx
            if (bit == 0 || bit == 64 || bit == 256) '1' else '0'
        }.concatToString()
        val source = "(declare-const x (_ BitVec $width)) (assert (= x (_ bv$value $width)))"

        val parsed = lower(source)

        assertEquals(SmtValue.BitVector(expectedBits), parsed.modelValues().getValue("x"))
    }

    // Solves for the source constants. Reconstruction evaluates every assertion on them.
    private fun SmtLibProblem.modelValues(): Map<String, SmtValue> =
        reconstructModel(satisfyingAssignment()).values.associate { it.first.name to it.second }

    private fun capture(source: String, control: ExecutionControl = ExecutionControl.Never): SmtReduction =
        captureSmtSource(SExprReader(source).readAll(), control)

    // Lowers the source terms the elimination leaves, as a script that the export declines does.
    private fun lower(source: String, control: ExecutionControl = ExecutionControl.Never): SmtLibProblem =
        lowerSmtReduction(
            eliminateSmtWords(capture(source, control), control), DEFAULT_UNBOUNDED_INT_LO, DEFAULT_UNBOUNDED_INT_HI,
            ProblemSettings(), control,
            resolveSmtLibSemantics(DEFAULT_UNBOUNDED_INT_LO, DEFAULT_UNBOUNDED_INT_HI),
        )
}
