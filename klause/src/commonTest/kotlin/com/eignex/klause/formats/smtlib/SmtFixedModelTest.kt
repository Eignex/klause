package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class SmtFixedModelTest {
    private val unreadValues = modelValues { error(it) }

    // The model in which every encoding variable is false or exactly zero.
    private fun SmtLibProblem.zeroModel() = reconstructSessionModel(
        Sample(BooleanArray(encodingBoolVarNames.size), LongArray(encodingIntVarNames.size),
            DoubleArray(encodingRealVarNames.size), exactReals = List(encodingRealVarNames.size) { BigFraction.ZERO }),
    )

    private fun modelValues(read: (String) -> SmtValue): SmtModelValues = object : SmtModelValues {
        override fun checkpoint(units: Long) = Unit
        override fun boolean(name: String): Boolean = error(name)
        override fun integer(name: String): String = error(name)
        override fun real(name: String): String = error(name)
        override fun value(name: String): SmtValue = read(name)
    }

    @Test
    fun `declared pi keeps its retained value instead of the real-function constant`() {
        val parsed = admitSmt("(declare-const pi Real)")
        val model = parsed.zeroModel()

        val result = model.evaluate(SExpr.Atom("pi"))

        assertEquals("0.0", result)
    }

    @Test
    fun `declared exp keeps its total function table instead of the real-function extension`() {
        val parsed = admitSmt("(declare-fun exp (Real) Real)")
        val model = parsed.zeroModel()

        val result = model.evaluate(SExprReader("(exp 1.0)").readAll().single())

        assertEquals("0.0", result)
    }

    @Test
    fun `approximate real samples cannot become certified retained interpretations`() {
        val parsed = admitSmt("(declare-const x Real)")
        val sample = Sample(BooleanArray(parsed.encodingBoolVarNames.size), LongArray(parsed.encodingIntVarNames.size),
            DoubleArray(parsed.encodingRealVarNames.size))

        assertFailsWith<IllegalArgumentException> { parsed.reconstructSessionModel(sample) }
    }

    @Test
    fun `direct source reconstruction retains implicit named definitions`() {
        val parsed = admitSmt("(assert (! true :named label))")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf()))

        val result = model.evaluate(SExpr.Atom("label"))

        assertEquals("true", result)
    }

    @Test
    fun `a stop while normalizing the source should surface as cancellation`() {
        val parsed = admitSmt("(assert true)")
        val sample = Sample(booleanArrayOf(), longArrayOf())
        var polls = 0
        parsed.reconstructSessionModel(sample, ExecutionControl {
            polls++
            false
        })
        val lastPoll = polls
        polls = 0

        // Normalizing the source is the last step that polls.
        assertFailsWith<CancellationException> {
            parsed.reconstructSessionModel(sample, ExecutionControl { ++polls == lastPoll })
        }
    }

    @Test
    fun `rendered models define only the symbols the source declares`() {
        val parsed = admitSmt("""
            (declare-const x Real)
            (define-fun positive ((y Real)) Bool (> y 0.0))
            (define-const half Real (/ 1.0 2.0))
            (assert (! (not (positive x)) :named nonpositive))
        """.trimIndent())
        val model = parsed.zeroModel()

        val response = model.render()

        assertEquals("((define-fun x () Real 0.0))", response)
    }

    @Test
    fun `quoted indexed operator symbols retain their standard bitvector identity`() {
        val parsed = admitSmt("")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf()))

        val result = model.evaluate(SExprReader("((_ |extract| 0 0) (_ |bv10| 4))").readAll().single())

        assertEquals("#b0", result)
    }

    @Test
    fun `rotation queries reduce arbitrary numeral indices to the word width`() {
        val parsed = admitSmt("")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf()))

        val result = model.evaluate(SExprReader("((_ rotate_left 18446744073709551617) #b1001)")
            .readAll().single())

        assertEquals("#b0011", result)
    }

    @Test
    fun `numeric symbol binders keep numeral literals distinct from quoted identifiers`() {
        val parsed = admitSmt("")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf()))
        val terms = listOf("(let ((|1| 9)) 1)", "(let ((|1| 9)) |1|)")

        val results = terms.map { model.evaluate(SExprReader(it).readAll().single()) }

        assertEquals(listOf("1", "9"), results)
    }

    @Test
    fun `Boolean constants retain quoted and qualified builtin identity`() {
        val parsed = admitSmt("")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf()))
        val terms = listOf("true", "|true|", "(as |true| Bool)")

        val results = terms.map { model.evaluate(SExprReader(it).readAll().single()) }

        assertEquals(listOf("true", "true", "true"), results)
        assertFailsWith<UnsupportedSmtException> {
            model.evaluate(SExprReader("(let ((|true| false)) true)").readAll().single())
        }
    }

    @Test
    fun `qualified helper calls retain quoted grammar-word identities`() {
        val parsed = admitSmt("(define-fun |let| ((x Int)) Int (+ x 1))")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf()))

        val result = model.evaluate(SExprReader("((as |let| Int) 2)").readAll().single())

        assertEquals("3", result)
        assertEquals("true", model.evaluate(SExpr.Atom("|true|")))
    }

    @Test
    fun `polymorphic helper queries specialize type qualifiers at their actual rank`() {
        val parsed = admitSmt("""
            (declare-sort-parameter A)
            (define-fun identity ((x A)) A x)
        """.trimIndent())
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf()))

        val result = model.evaluate(SExprReader("((as identity (_ BitVec 4)) #b1010)").readAll().single())

        assertEquals("#b1010", result)
    }

    @Test
    fun `algebraic queries retain native authority across different root representations`() {
        val roots = AlgebraicArithmetic()
        val first = roots.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val second = roots.roots(RationalPolynomial.of(-4, 0, 0, 0, 1)).last()
        val parsed = admitSmt("(declare-const a Real) (declare-const b Real)")
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0, 0.0),
            algebraicReals = listOf(first, second))

        val model = parsed.reconstructSessionModel(sample)

        assertEquals("true", model.evaluate(SExprReader("(= a b)").readAll().single()))
        assertEquals("true", model.evaluate(SExprReader("(= (- a b) 0.0)").readAll().single()))
    }

    @Test
    fun `division queries reuse the checked zero divisor interpretation`() {
        val values = modelValues { name ->
            when (name) {
                "@operation:div" -> SmtValue.Function(listOf(SmtSort.Int, SmtSort.Int),
                    listOf(listOf(SmtValue.Integer("3"), SmtValue.Integer("0")) to SmtValue.Integer("7")),
                    SmtValue.Integer("9"))
                else -> error(name)
            }
        }
        val model = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), values, ExecutionControl.Never)

        val observed = model.evaluate(SExprReader("(div 3 0)").readAll().single())
        val unseen = model.evaluate(SExprReader("(div 4 0)").readAll().single())

        assertEquals("7", observed)
        assertEquals("9", unseen)
    }

    @Test
    fun `wrong constructor selector queries retain distinct polymorphic rank tables`() {
        val source = SExprReader("""
            (declare-datatypes ((Box 1)) ((par (A) ((none) (some (value A))))))
        """.trimIndent()).readAll()
        val intBox = SmtSort.Uninterpreted("Box", listOf(SmtSort.Int))
        val boolBox = SmtSort.Uninterpreted("Box", listOf(SmtSort.Bool))
        val interpretations = mapOf(
            smtSelectorInterpretationKey("value", intBox, SmtSort.Int) to
                SmtValue.Function(listOf(intBox), emptyList(), SmtValue.Integer("7")),
            smtSelectorInterpretationKey("value", boolBox, SmtSort.Bool) to
                SmtValue.Function(listOf(boolBox), emptyList(), SmtValue.Boolean(true)),
        )
        val values = modelValues { interpretations[it] ?: error(it) }
        val model = SmtFixedModel(source, SmtSourceModel(emptyList()), values, ExecutionControl.Never)

        val integer = model.evaluate(SExprReader("((as value Int) (as none (Box Int)))").readAll().single())
        val boolean = model.evaluate(SExprReader("((as value Bool) (as none (Box Bool)))").readAll().single())

        assertEquals("7", integer)
        assertEquals("true", boolean)
    }

    @Test
    fun `bitvector queries preserve indexed wiring and overflow semantics`() {
        val parsed = admitSmt("(declare-const x (_ BitVec 4))")
        val model = parsed.reconstructSessionModel(Sample(BooleanArray(parsed.model.numBoolVars), longArrayOf()))

        val term = SExprReader("((_ extract 3 0) (concat #b1111 (bvadd x #b1010)))").readAll().single()

        assertEquals("#b1010", model.evaluate(term))
        assertEquals("true", model.evaluate(SExprReader("(bvuaddo #b1111 #b0001)").readAll().single()))
    }

    @Test
    fun `queries reject malformed arities before touching the retained model`() {
        val parsed = admitSmt("(declare-const p Bool)")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(true), longArrayOf()))

        assertFailsWith<UnsupportedSmtException> {
            model.evaluate(SExprReader("(not p p)").readAll().single())
        }
        assertEquals("true", model.evaluate(SExpr.Atom("p")))
    }

    @Test
    fun `lazy polymorphic queries keep the fixed family at a previously unseen rank`() {
        val parsed = admitSmt("""
            (declare-sort-parameter A)
            (declare-const x A)
            (assert (= x x))
        """.trimIndent())
        val sample = Sample(BooleanArray(parsed.encodingBoolVarNames.size),
            LongArray(parsed.encodingIntVarNames.size), DoubleArray(parsed.encodingRealVarNames.size),
            exactReals = List(parsed.encodingRealVarNames.size) { BigFraction.ZERO })
        val model = parsed.reconstructSessionModel(sample)
        val term = SExprReader("(as x (_ BitVec 129))").readAll().single()

        val first = model.evaluate(term)
        val second = model.evaluate(term)

        assertEquals("#b" + "0".repeat(129), first)
        assertEquals(first, second)
    }

    @Test
    fun `datatype operators named like real extensions retain constructor and selector semantics`() {
        val source = SExprReader("(declare-datatype Box ((exp (log Real))))").readAll()
        val model = SmtFixedModel(source, SmtSourceModel(emptyList()), unreadValues, ExecutionControl.Never)

        val constructed = model.evaluate(SExprReader("(exp 0.0)").readAll().single())
        val selected = model.evaluate(SExprReader("(log (exp 0.0))").readAll().single())

        assertEquals("(exp 0.0)", constructed)
        assertEquals("0.0", selected)
    }

    @Test
    fun `match catch all variable may share a constructor name from another datatype`() {
        val source = SExprReader("(declare-datatype A ((a))) (declare-datatype B ((b)))").readAll()
        val model = SmtFixedModel(source, SmtSourceModel(emptyList()), unreadValues, ExecutionControl.Never)

        val matched = model.evaluate(SExprReader("(match a ((b (= b a))))").readAll().single())

        assertEquals("true", matched)
    }

    @Test
    fun `match catch all variable binds quoted underscore symbol`() {
        val source = SExprReader("(declare-datatype A ((a1) (a2)))").readAll()
        val model = SmtFixedModel(source, SmtSourceModel(emptyList()), unreadValues, ExecutionControl.Never)

        val matched = model.evaluate(SExprReader("(let ((|_| a2)) (match a1 ((|_| |_|))))").readAll().single())

        assertEquals("a1", matched)
    }

    @Test
    fun `integer power above the old exponent ceiling evaluates exactly and respects caller budgets`() {
        val term = SExprReader("(** 2 100001)").readAll().single()
        val openModel = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), unreadValues, ExecutionControl.Never)

        val result = openModel.evaluate(term)

        assertEquals(BIG_ONE shl 100_001, parseBigInt(result))

        var work = 0L
        val tight = ExecutionControl(Cancellation { work >= 500L }, WorkMeter { work += it })
        val boundedModel = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), unreadValues, tight)
        assertFailsWith<CancellationException> { boundedModel.evaluate(term) }
    }

    @Test
    fun `model evaluation past the old work ceiling succeeds under an open budget and cancels under a tight one`() {
        val term = SExprReader("(_ bv5 100005)").readAll().single()
        val openModel = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), unreadValues, ExecutionControl.Never)

        val result = openModel.evaluate(term)

        assertEquals("#b" + "0".repeat(100_002) + "101", result)

        var work = 0L
        val tight = ExecutionControl(Cancellation { work >= 1_000L }, WorkMeter { work += it })
        val boundedModel = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), unreadValues, tight)
        assertFailsWith<CancellationException> { boundedModel.evaluate(term) }
    }

    @Test
    fun `floor evaluation translates arithmetic interruption to cancellation`() {
        val term = SExprReader("(to_int (exp 1.0))").readAll().single()
        val openModel = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), unreadValues, ExecutionControl.Never)
        assertEquals("2", openModel.evaluate(term))

        var polls = 0
        val tight = ExecutionControl { ++polls >= 30 }
        val boundedModel = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), unreadValues, tight)
        assertFailsWith<CancellationException> { boundedModel.evaluate(term) }
    }

    @Test
    fun `wide symbolic real power evaluates without flattening products`() {
        val power = SExprReader("(^ (exp 1.0) 2147483648)").readAll().single()
        val equality = SExprReader("(= (^ (exp 1.0) 2147483648) (^ (exp 1.0) 2147483648))").readAll().single()
        val model = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), unreadValues, ExecutionControl.Never)

        val rendered = model.evaluate(power)

        assertTrue(rendered.contains("(^ "))
        assertTrue(rendered.length < 1_000)
        assertEquals("true", model.evaluate(equality))
    }

    @Test
    fun `qualified identifier evaluates local let binding over global symbols`() {
        val cases = listOf(
            "(declare-const c Int) (assert (= c 7))" to longArrayOf(7L),
            "(define-fun c () Int 7)" to longArrayOf(),
        )

        for ((source, ints) in cases) {
            val model = admitSmt(source).reconstructSessionModel(Sample(booleanArrayOf(), ints))

            assertEquals("5", model.evaluate(SExprReader("(let ((c 5)) (as c Int))").readAll().single()))
        }
    }

    @Test
    fun `wide indexed bitvector numerals evaluate with exact MSB bit order`() {
        val width = 257
        val value = (BIG_ONE shl 256) + (BIG_ONE shl 128) + (BIG_ONE shl 63) + BIG_ONE
        val term = SExprReader("(_ bv$value $width)").readAll().single()
        val model = SmtFixedModel(emptyList(), SmtSourceModel(emptyList()), unreadValues, ExecutionControl.Never)

        val expected = "#b" + CharArray(width) { idx ->
            val bit = width - 1 - idx
            if (bit == 0 || bit == 63 || bit == 128 || bit == 256) '1' else '0'
        }.concatToString()
        assertEquals(expected, model.evaluate(term))
    }

    @Test
    fun `many query evaluations over scalar declarations should stay within a linear work budget`() {
        val count = 250
        val source = buildString {
            for (i in 0 until count) appendLine("(declare-const x$i Int)")
        }.let { SExprReader(it).readAll() }
        val entries = List(count) { i ->
            SmtSourceDeclaration("x$i", emptyList(), SmtSort.Int) to SmtValue.Integer(i.toString())
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 40_000L }, WorkMeter { work += it })
        val model = SmtFixedModel(source, SmtSourceModel(entries), unreadValues, control)

        for (i in 0 until count) {
            assertEquals(i.toString(), model.evaluate(SExpr.Atom("x$i")))
        }
        assertTrue(work < 40_000L)
    }

    @Test
    fun `many query evaluations over uninterpreted declarations should reuse abstract values linearly`() {
        val count = 200
        val sort = SmtSort.Uninterpreted("U")
        val source = buildString {
            appendLine("(declare-sort U 0)")
            for (i in 0 until count) appendLine("(declare-const u$i U)")
        }.let { SExprReader(it).readAll() }
        val entries = List(count) { i ->
            SmtSourceDeclaration("u$i", emptyList(), sort) to SmtValue.Uninterpreted(sort, "@u$i")
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 40_000L }, WorkMeter { work += it })
        val model = SmtFixedModel(source, SmtSourceModel(entries), unreadValues, control)

        for (i in 0 until count) {
            assertEquals("(as @u$i U)", model.evaluate(SExpr.Atom("u$i")))
        }
        assertEquals("true", model.evaluate(SExprReader("(= @u0 u0)").readAll().single()))
        assertTrue(work < 40_000L)
    }

    @Test
    fun `query local named definitions should stay isolated across evaluations`() {
        val parsed = admitSmt("(declare-const x Int) (assert (= x 4))")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf(4L)))

        assertEquals("5", model.evaluate(SExprReader("(! (+ x 1) :named plus_one)").readAll().single()))
        assertFailsWith<UnsupportedSmtException> {
            model.evaluate(SExpr.Atom("plus_one"))
        }
    }

    @Test
    fun `failed queries with named definitions should not leak into later evaluations`() {
        val parsed = admitSmt("(declare-const x Int) (assert (= x 4))")
        val model = parsed.reconstructSessionModel(Sample(booleanArrayOf(), longArrayOf(4L)))

        assertFailsWith<UnsupportedSmtException> {
            model.evaluate(SExprReader("(and (! true :named broken_lbl) 1)").readAll().single())
        }
        assertFailsWith<UnsupportedSmtException> {
            model.evaluate(SExpr.Atom("broken_lbl"))
        }
        assertEquals("4", model.evaluate(SExpr.Atom("x")))
    }
}
