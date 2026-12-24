package com.eignex.klause.formats.smtlib

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtGroundFunctionsTest : RuntimeInitializedTest() {
    @Test
    fun `alias formals do not replace lexically captured free sorts`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (define-sort Captured () U)
            (define-sort Alias (U) Captured)
            (declare-const a (Alias Bool))
            (declare-const b (Alias Bool))
            (declare-const c (Alias Bool))
            (assert (distinct a b c))
        """.trimIndent())

        val assignment = parsed.satisfyingAssignment()
        val model = parsed.reconstructModel(assignment)
        assertEquals(setOf(SmtSort.Uninterpreted("U")), model.values.map { it.first.result }.toSet())
    }

    @Test
    fun `shadowing alias parameters preserve equality with captured source sorts`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (define-sort Captured () U)
            (define-sort Alias (U) Captured)
            (declare-const a (Alias Int))
            (declare-const b U)
            (assert (= a b))
        """.trimIndent())

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `shadowing alias parameters cannot admit numeric terms at captured free sorts`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("""
                (declare-sort U 0)
                (define-sort Captured () U)
                (define-sort Alias (U) Captured)
                (declare-const a (Alias Int))
                (assert (= a 0))
            """.trimIndent())
        }
    }

    @Test
    fun `quoted underscore sort constructors retain their declared rank`() {
        val parsed = admitSmt("""
            (declare-sort |_| 1)
            (declare-const x (|_| Int))
            (assert (= x x))
        """.trimIndent())

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `quoted grammar words remain ordinary declared function symbols`() {
        val parsed = admitSmt("""
            (declare-fun |let| (Bool) Bool)
            (define-fun |as| ((x Bool)) Bool (|let| x))
            (assert (|as| true))
            (assert (not (|let| true)))
        """.trimIndent())

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `quoted Core constants and sorts retain interpreted meaning`() {
        val parsed = admitSmt("""
            (declare-const word (_ BitVec 1))
            (declare-const flag |Bool|)
            (declare-const n |Int|)
            (declare-const r |Real|)
            (assert |true|)
            (assert (= flag |false|))
            (assert (= n 1))
            (assert (= r 1.0))
            (assert flag)
        """.trimIndent())

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `equal arguments require equal uninterpreted results`() {
        val cases = listOf(
            "(declare-const a Int) (declare-const b Int) (declare-fun f (Int) Int) " +
                "(assert (= a b)) (assert (distinct (f a) (f b)))",
            "(declare-const a Real) (declare-const b Real) (declare-fun f (Real) Real) " +
                "(assert (= a b)) (assert (distinct (f a) (f b)))",
            "(declare-const a Bool) (declare-const b Bool) (declare-fun f (Bool) Int) " +
                "(assert (= a b)) (assert (distinct (f a) (f b)))",
            "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-fun f (U) U) " +
                "(assert (= a b)) (assert (distinct (f a) (f b)))",
        )

        for (text in cases) {
            val parsed = admitSmt(text)
            assertIs<OpenTheoryResult.Unsat>(parsed.solveSource(), text)
        }
    }

    @Test
    fun `finite function lookups preserve congruence through nested applications`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-const x U)
            (declare-fun f (U) U)
            (assert (distinct a b))
            (assert (= (f a) b))
            (assert (= (f b) a))
            (assert (or (= x a) (= b x)))
            (assert (distinct (f (f x)) x))
        """.trimIndent())

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `congruence includes arguments outside proven finite coverage`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-const x U)
            (declare-const y U)
            (declare-const gate Bool)
            (declare-fun f (U) U)
            (assert (distinct a b))
            (assert (= (f a) a))
            (assert (= (f b) b))
            (assert (or (= x a) (= b x)))
            (assert gate)
            (assert (ite gate (= x y) true))
            (assert (distinct (f x) (f y)))
        """.trimIndent())

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `finite function lookups keep integer bounds closed`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-const x U)
            (declare-const y U)
            (declare-fun f (U U) U)
            (assert (distinct a b))
            (assert (and (= (f a a) a) (= (f a b) b) (= (f b a) b) (= (f b b) a)))
            (assert (or (= x a) (= x b)))
            (assert (or (= y a) (= y b)))
            (assert (= (f x y) b))
        """.trimIndent())

        val bounds = parsed.model.intBounds

        assertTrue((0 until bounds.size).all { bounds.hasLower(it) && bounds.hasUpper(it) })
    }

    @Test
    fun `finite function table reduction finishes within source work allowance`() {
        val source = buildString {
            appendLine("(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-fun f (U U) U)")
            appendLine("(assert (distinct a b))")
            appendLine("(assert (and (= (f a a) a) (= (f a b) b) (= (f b a) b) (= (f b b) a)))")
            for (index in 0 until 80) {
                appendLine("(declare-const x$index U) (declare-const y$index U)")
                appendLine("(assert (and (or (= x$index a) (= b x$index)) (or (= y$index a) (= y$index b))))")
                appendLine("(assert (= (f x$index y$index) a))")
            }
        }
        val input = captureSmtSource(SExprReader(source).readAll(), ExecutionControl.Never)
        val allowance = 16_000L
        var work = 0L
        val cancellation = ExecutionControl(Cancellation { work >= allowance }, WorkMeter { work += it })

        reduceSmtGroundFunctions(input, cancellation)

        assertTrue(work < allowance)
    }

    @Test
    fun `interpreted integer arguments and results retain arbitrary precision`() {
        val parsed = admitSmt("""
            (declare-const x Int)
            (declare-fun f (Int) Int)
            (assert (= x 1000000000000000000000000000000))
            (assert (= (f x) 2000000000000000000000000000000))
        """.trimIndent())

        val assignment = parsed.satisfyingAssignment()
        val model = parsed.reconstructModel(assignment::boolValue, assignment::intValue, assignment::realValue)
        val function = assertIs<SmtValue.Function>(model.values.single { it.first.name == "f" }.second)
        assertEquals(SmtValue.Integer("2000000000000000000000000000000"), function.entries.single().second)
    }

    @Test
    fun `integer coordinates retain real ranks in function arguments`() {
        val parsed = admitSmt("""
            (declare-const n Int)
            (declare-fun f (Real) Bool)
            (assert (= n 3))
            (assert (f n))
        """.trimIndent())

        val assignment = parsed.satisfyingAssignment()
        val values = parsed.reconstructModel(assignment).values.associate { it.first.name to it.second }

        val function = assertIs<SmtValue.Function>(values.getValue("f"))
        assertEquals(SmtValue.Integer("3"), values.getValue("n"))
        assertEquals(listOf(SmtSort.Real), function.parameters)
        assertEquals(listOf(SmtValue.Real("3.0")) to SmtValue.Boolean(true), function.entries.single())
    }

    @Test
    fun `congruence uses exact arithmetic equality of arguments`() {
        val parsed = admitSmt("""
            (declare-fun f (Real Int Bool) Int)
            (assert (distinct (f 0.5 (+ 1 1) (not false)) (f (/ 1 2) 2 true)))
        """.trimIndent())

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `free sort witnesses reconstruct typed total functions`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-fun f (U) U)
            (assert (distinct a b))
            (assert (= (f a) b))
            (assert (= (f b) a))
        """.trimIndent())

        val assignment = parsed.satisfyingAssignment()
        val model = parsed.reconstructModel(assignment::boolValue, assignment::intValue, assignment::realValue)
        val values = model.values.associate { it.first.name to it.second }
        val function = assertIs<SmtValue.Function>(values.getValue("f"))
        assertEquals(values.getValue("b"), function.entries.single { it.first == listOf(values.getValue("a")) }.second)
        assertEquals(values.getValue("a"), function.entries.single { it.first == listOf(values.getValue("b")) }.second)
        assertIs<SmtValue.Uninterpreted>(function.default)
        assertTrue(model.toSmtLib().contains("(as @klause.u"))
    }

    @Test
    fun `free sort identities do not appear in public integer name maps`() {
        val parsed = admitSmt("(declare-sort U 0) (declare-const a U) (declare-const n Int)")

        assertEquals(setOf("n"), parsed.intVarNames.keys)
        assertTrue(parsed.boolVarNames.isEmpty())
        assertTrue(parsed.realVarNames.isEmpty())
    }

    @Test
    fun `unused functions have source typed defaults`() {
        val parsed = admitSmt("(declare-sort U 0) (declare-fun f (Int) U)")

        val assignment = parsed.satisfyingAssignment()
        val model = parsed.reconstructModel(assignment::boolValue, assignment::intValue, assignment::realValue)
        val function = assertIs<SmtValue.Function>(model.values.single().second)
        assertEquals(emptyList(), function.entries)
        assertEquals(SmtSort.Uninterpreted("U"), assertIs<SmtValue.Uninterpreted>(function.default).sort)
    }

    @Test
    fun `ground function defaults remain coherent across independent retained interpretations`() {
        val parsed = admitSmt("""
            (declare-fun f (Bool) Bool)
            (declare-fun g (Bool) Bool)
            (define-sort Flag () Bool)
            (declare-fun unused (Flag) Flag)
            (assert (f true))
            (assert (not (g true)))
        """.trimIndent())

        val assignment = parsed.satisfyingAssignment()
        val interpretations = parsed.reconstructModel(assignment).values.associate { it.first.name to it.second }
        val model = parsed.reconstructSessionModel(assignment)

        assertEquals("true", model.evaluate(SExprReader("(f true)").readAll().single()))
        assertEquals("false", model.evaluate(SExprReader("(g true)").readAll().single()))
        for (name in listOf("f", "g", "unused")) {
            val function = assertIs<SmtValue.Function>(interpretations.getValue(name))
            assertEquals(listOf(SmtSort.Bool), function.parameters)
            val default = assertIs<SmtValue.Boolean>(function.default).toSmtLib()
            assertEquals(default, model.evaluate(SExprReader("($name false)").readAll().single()))
        }
    }

    @Test
    fun `macro expansion and parallel lets preserve their lexical bindings`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-fun f (U) U)
            (define-fun g ((x U)) U (f x))
            (assert (distinct a b))
            (assert (let ((a b) (b a)) (distinct (g a) (f b))))
        """.trimIndent())

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `function arguments can use zero arity declarations and qualified constants`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-fun a () U)
            (declare-fun f (U) U)
            (assert (distinct (f a) (f (as a U))))
        """.trimIndent())

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `function variables do not capture previously generated symbols`() {
        val original = captureSmtSource(SExprReader("(declare-const n Int)").readAll(), ExecutionControl.Never)
        val commands = SExprReader("""
            (declare-const n Int)
            (declare-const @klause.uf.0 Int)
            (declare-fun f (Int) Int)
            (assert (= @klause.uf.0 1))
            (assert (= n @klause.uf.0))
            (assert (= (f @klause.uf.0) 2))
        """.trimIndent()).readAll()
        val reduced = reduceSmtGroundFunctions(original.copy(commands = commands), ExecutionControl.Never)
        val parsed = lowerSmtReduction(reduced, Long.MIN_VALUE, Long.MAX_VALUE, ProblemSettings(),
            ExecutionControl.Never, smtLibSemantics.resolve())

        val assignment = parsed.satisfyingAssignment()
        val model = parsed.reconstructModel(assignment::boolValue, assignment::intValue, assignment::realValue)
        assertEquals(SmtValue.Integer("1"), model.values.single { it.first.name == "n" }.second)
    }

    @Test
    fun `quoted numeral symbols remain distinct from numeric arguments`() {
        val parsed = admitSmt("""
            (declare-const |0| Int)
            (declare-fun f (Int) Int)
            (assert (= |0| 2))
            (assert (distinct (f |0|) (f 0)))
        """.trimIndent())

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `integer declaration overrides do not constrain function results or free identities`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-const n Int)
            (declare-fun f (U) Int)
            (assert (= n 100))
            (assert (distinct a b))
            (assert (= (f a) 1000000))
        """.trimIndent(), unboundedIntLo = 100, unboundedIntHi = 101)

        val assignment = parsed.satisfyingAssignment()
        val model = parsed.reconstructModel(assignment)
        val function = assertIs<SmtValue.Function>(model.values.single { it.first.name == "f" }.second)
        assertEquals(SmtValue.Integer("1000000"), function.entries.single().second)
    }

    @Test
    fun `free sort erasure does not admit ill typed terms`() {
        val cases = listOf("(assert (= a b))", "(assert (= (+ a 1) 2))", "(assert (= (f b) a))")

        for (assertion in cases) {
            assertFailsWith<UnsupportedSmtException> {
                admitSmt("(declare-sort U 0) (declare-sort V 0) " +
                    "(declare-const a U) (declare-const b V) (declare-fun f (U) U) $assertion")
            }
        }
    }

    @Test
    fun `sort aliases substitute their parameters simultaneously`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-sort V 0)
            (define-sort First (A B) A)
            (define-sort Other (U) (First U V))
            (declare-const a (Other Int))
            (declare-fun f ((First Int Real)) Int)
            (assert (= a 7))
            (assert (distinct (f a) (f 7)))
        """.trimIndent())

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `sort aliases preserve interpreted scalar declarations`() {
        val parsed = admitSmt("""
            (define-sort Count () Int)
            (declare-const n Count)
            (assert (= n 1000000000000000000000000000000))
        """.trimIndent())

        val assignment = parsed.satisfyingAssignment()
        assertEquals("1000000000000000000000000000000", assignment.intValue(parsed.intVarNames.getValue("n")))
    }

    @Test
    fun `sort aliases cannot refer to themselves or later declarations`() {
        val cases = listOf("(define-sort A () A)", "(define-sort A () B) (declare-sort B 0)")

        for (text in cases) assertFailsWith<UnsupportedSmtException> { admitSmt(text) }
    }

    @Test
    fun `result qualifications check source types without coercion`() {
        val parsed = admitSmt("""
            (declare-sort U 0)
            (declare-const a U)
            (declare-fun f (U) U)
            (assert (distinct ((as f U) a) (f a)))
        """.trimIndent())

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `qualifying a user function does not cast its result`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(declare-fun f (Int) Int) (assert (= ((as f Real) 1) 1.0))")
        }
    }

    @Test
    fun `nested shared lets over uninterpreted functions preserve DAG sharing`() {
        val depth = 28
        val script = buildString {
            appendLine("(declare-const x Int)")
            appendLine("(declare-fun f (Int) Int)")
            append("(assert ")
            for (i in 0 until depth) {
                val rhs = if (i == 0) "(= (f x) 1)" else "(and a${i - 1} a${i - 1})"
                append("(let ((a$i $rhs)) ")
            }
            append("a${depth - 1}")
            repeat(depth) { append(')') }
            appendLine(")")
        }

        var work = 0L
        val cancellation = ExecutionControl(Cancellation { work >= 50_000L }, WorkMeter { work += it })
        val parsed = admitSmt(script, cancellation = cancellation)

        val sat = assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
        val model = parsed.reconstructModel(sat.assignment)
        val fValue = assertIs<SmtValue.Function>(model.values.single { it.first.name == "f" }.second)
        assertEquals(SmtValue.Integer("1"), fValue.entries.single().second)
    }

    @Test
    fun `distinct argument groups allow distinct function values`() {
        val count = 12
        val script = buildString {
            appendLine("(declare-fun f (Int) Int)")
            for (i in 0 until count) {
                appendLine("(declare-const c$i Int)")
                appendLine("(declare-const a$i Int)")
                appendLine("(assert (= a$i c$i))")
                appendLine("(assert (= (f a$i) $i))")
            }
            append("(assert (distinct ")
            for (i in 0 until count) append("c$i ")
            appendLine("))")
        }

        val parsed = admitSmt(script)
        val sat = assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
        val model = parsed.reconstructModel(sat.assignment)
        val fValue = assertIs<SmtValue.Function>(model.values.single { it.first.name == "f" }.second)
        assertEquals(count, fValue.entries.size)
    }

    @Test
    fun `equality chain enforces congruence on function results`() {
        val script = """
            (declare-fun f (Int) Int)
            (declare-const x Int)
            (declare-const y Int)
            (declare-const z Int)
            (assert (= x y))
            (assert (= y z))
            (assert (distinct (f x) (f z)))
        """.trimIndent()

        val parsed = admitSmt(script)

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `function expansion observes the source cancellation allowance`() {
        var work = 0L
        val cancellation = ExecutionControl(Cancellation { work >= 100 }, WorkMeter { work += it })
        val applications = (0..40).joinToString(" ") { "(assert (= (f $it) $it))" }

        assertFailsWith<CancellationException> {
            admitSmt("(declare-fun f (Int) Int) $applications", cancellation = cancellation)
        }
        assertTrue(work >= 100)
    }
}
