package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtGroundDatatypesTest {
    private val unseeded = BacktrackParams()

    @Test
    fun `quoted equality retains boolean sort inside constructors`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-datatype Box ((box (field Bool))))
            (assert (field (box (|=| 1 1))))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `quoted real conversion retains its result sort inside constructors`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-datatype Box ((box (field Real))))
            (assert (= (field (box (|to_real| 1))) 1.0))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `datatype constructors named log remain productive with global sort parameters`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype N ((z) (log (pred N))))
            (assert (= (log z) (log z)))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `datatype selectors named log remain productive with global sort parameters`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype Box ((box (log Int))))
            (assert (= (log (box 7)) 7))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `quoted grammar functions retain their spelling through datatype exposure`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-datatype Box ((box (field Int))))
            (declare-fun |let| (Int) Int)
            (assert (= (|let| (field (box 1))) 2))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion keeps nullary constructors distinct from source marker names`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype Color ((red) (green)))
            (declare-const |datatype:red| Color)
            (assert (distinct red |datatype:red|))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion keeps constructor names distinct from symbol identity markers`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype Choice ((|symbol:0:f| (field Int)) (other)))
            (declare-fun f (Int) Choice)
            (assert (distinct (|symbol:0:f| 1) (f 1)))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion preserves constructor disjointness`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-sort-parameter A)
            (declare-datatype Color ((red) (green)))
            (assert (= red green))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion refutes different tester results on successors`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-sort-parameter A)
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (assert (let ((x (succ zero)) (y (succ (succ zero))))
                (and (distinct x y) (not (= ((_ is succ) x) ((_ is succ) y))))))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion preserves negative constructor testers`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-sort-parameter A)
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (assert ((_ is succ) zero))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion retains match field bindings`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype Option ((none) (some (field Int))))
            (declare-const x Option)
            (assert (= (match x ((none 0) ((some v) v))) 1))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion preserves match constructor guards`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-sort-parameter A)
            (declare-datatype Option ((none) (some (field Int))))
            (assert (= (match none ((none 0) ((some v) v))) 1))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion retains match catch all bindings`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype Option ((none) (some (field Int))))
            (declare-const x Option)
            (assert (= x (some 3)))
            (assert (= (let ((v 9)) (match x ((none v) (rest (field rest))))) 3))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion preserves lexical match field shadowing`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype Option ((none) (some (field Int))))
            (assert (= (let ((v 9)) (match (some 3) ((none v) ((some v) v)))) 3))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion retains qualified phantom constructor ranks`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype Phantom (par (T) ((none) (some (field Int)))))
            (declare-const x (Phantom Bool))
            (assert (distinct x (as none (Phantom Bool))))
            (assert (= x ((as some (Phantom Bool)) 7)))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `polymorphic expansion retains qualified numeric constructor ranks`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort-parameter A)
            (declare-datatype Box (par (T) ((box (field T)))))
            (declare-const x (Box Real))
            (assert (= x ((as box (Box Real)) 1)))
            (assert (= (field x) 1.0))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `different enumeration constructors are distinct`() {
        val parsed = admitSmt("(declare-datatype Color ((red) (green))) (assert (= red green))")

        val result = parsed.solveThroughSetup(unseeded)

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `enumeration values exhaust a finite sort`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-datatype Color ((red) (green)))
            (declare-const x Color)
            (assert (distinct x red green))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `constructor equality preserves fields`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-datatype Pair ((pair (first Int) (second Bool))))
            (assert (= (pair 1 true) (pair 2 true)))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `recursive values cannot contain themselves`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-datatype List ((nil) (cons (head Int) (tail List))))
            (declare-const x List)
            (assert (= x (cons 7 x)))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `mutually recursive cycles are refuted`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-datatypes ((A 0) (B 0))
                (((a0) (a (toB B))) ((b0) (b (toA A)))))
            (declare-const x A)
            (declare-const y B)
            (assert (= x (a y)))
            (assert (= y (b x)))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `qualified parametric constructors retain their instantiation`() {
        val parsed = admitSmt("""
            (declare-datatypes ((Option 1)) ((par (T) ((none) (some (value T))))))
            (declare-const x (Option Int))
            (assert (= x (some 7)))
            (assert (distinct x (as none (Option Int))))
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment
        val model = parsed.reconstructModel(assignment)

        assertEquals("((as some (Option Int)) 7)", model.values.single().second.toSmtLib())
        assertTrue(parsed.intVarNames.isEmpty())
    }

    @Test
    fun `testers and selectors constrain the original constructor`() {
        val parsed = admitSmt("""
            (declare-datatype List ((nil) (cons (head Int) (tail List))))
            (declare-const x List)
            (assert ((_ is cons) x))
            (assert (= (head x) 42))
            (assert (= (tail x) nil))
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment
        val model = parsed.reconstructModel(assignment)

        assertEquals("(cons 42 nil)", model.values.single().second.toSmtLib())
    }

    @Test
    fun `wrong constructor selectors are total and consistent`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-datatype Option ((none) (some (value Int))))
            (declare-const x Option)
            (assert (= x none))
            (assert (= (value none) 19))
            (assert (distinct (value x) 19))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `match binds constructor fields lexically`() {
        val parsed = admitSmt("""
            (declare-datatype Option ((none) (some (value Int))))
            (declare-const result Int)
            (assert (= result (let ((x 10)) (match (some 3) ((none x) ((some x) (+ x 1)))))))
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment
        val model = parsed.reconstructModel(assignment)

        assertEquals("4", model.values.single().second.toSmtLib())
    }

    @Test
    fun `unconstrained recursive identities reconstruct distinct finite values`() {
        val parsed = admitSmt("""
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (declare-const x Nat)
            (declare-const y Nat)
            (declare-const z Nat)
            (assert (distinct x y z))
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment
        val model = parsed.reconstructModel(assignment)

        assertEquals(3, model.values.map { it.second.toSmtLib() }.toSet().size)
        assertTrue(model.values.all { it.second is SmtValue.Application })
    }

    @Test
    fun `finite record cardinality includes boolean array fields`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-datatype Record ((record (bits (Array Bool Bool)))))
            (declare-const a Record)
            (declare-const b Record)
            (declare-const c Record)
            (declare-const d Record)
            (declare-const e Record)
            (assert (distinct a b c d e))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `one assertion counts every exposed datatype application for cardinality`() {
        assertSolves<OpenTheoryResult.Unsat>("""
            (declare-datatype Record ((record (first Bool) (second Bool))))
            (declare-fun f (Int) Record)
            (assert (distinct (f 0) (f 1) (f 2) (f 3) (f 4)))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `array reads return actual datatype constructor values`() {
        val parsed = admitSmt("""
            (declare-datatype Color ((red) (green)))
            (declare-const a (Array Bool Color))
            (assert (= (select a false) red))
            (assert (= (select a true) green))
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment
        val array = assertIs<SmtValue.Array>(parsed.reconstructModel(assignment).values.single().second)

        assertTrue(array.default is SmtValue.Application)
        assertTrue(array.entries.all { it.second is SmtValue.Application })
    }

    @Test
    fun `unused datatype functions retain total constructor defaults`() {
        val parsed = admitSmt("""
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (declare-fun f (Nat) Nat)
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment
        val function = assertIs<SmtValue.Function>(parsed.reconstructModel(assignment).values.single().second)

        assertIs<SmtValue.Application>(function.default)
        assertEquals(listOf(SmtSort.Uninterpreted("Nat")), function.parameters)
    }

    @Test
    fun `nested parameter instantiations reconstruct across array fields`() {
        val parsed = admitSmt("""
            (declare-datatypes ((Box 1)) ((par (T) ((box (field T))))))
            (declare-const a (Array Bool (Box Bool)))
            (declare-const x (Box (Array Bool (Box Bool))))
            (assert (= (select a false) (box true)))
            (assert (= x (box a)))
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment
        val model = parsed.reconstructModel(assignment)

        val outer = assertIs<SmtValue.Application>(model.values.single { it.first.name == "x" }.second)
        assertIs<SmtValue.Array>(outer.arguments.single())
    }

    @Test
    fun `captured alias sorts are not replaced by datatype parameters`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-sort U 0)
            (define-sort Captured () U)
            (declare-datatype Box (par (U) ((box (field Captured)))))
            (declare-const a (Box Bool))
            (declare-const b (Box Bool))
            (declare-const c (Box Bool))
            (assert (distinct a b c))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `datatype fields reject unbound global type parameters`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(declare-sort-parameter A) (declare-datatype D ((ctor (field A))))")
        }
    }

    @Test
    fun `local datatype parameters may shadow global type parameters`() {
        val parsed = admitSmt("""
            (declare-sort-parameter A)
            (declare-datatype Box (par (A) ((box (field A)))))
            (declare-const x (Box Bool))
            (assert (= x (box true)))
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment

        assertEquals("((as box (Box Bool)) true)",
            parsed.reconstructModel(assignment).values.single().second.toSmtLib())
    }

    @Test
    fun `pi declarations retain their lexical meaning in datatype fields`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-datatype Box ((box (field Int))))
            (declare-const pi Int)
            (assert (= pi 7))
            (assert (= (field (box pi)) 7))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `wrong selector tables preserve the chosen observed value`() {
        val parsed = admitSmt("""
            (declare-datatype Option ((none) (some (field Int))))
            (assert (= (field none) 19))
        """.trimIndent())
        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment

        val interpretation = retained(parsed, assignment) { values ->
            values.value(smtSelectorInterpretationKey("field", SmtSort.Uninterpreted("Option"), SmtSort.Int))
        }

        val table = assertIs<SmtValue.Function>(interpretation)
        assertTrue(table.entries.any { (arguments, result) ->
            arguments.single() == SmtValue.Application("none", emptyList()) && result == SmtValue.Integer("19")
        })
        assertIs<SmtValue.Integer>(table.default)
    }

    @Test
    fun `polymorphic selector tables retain separate result ranks`() {
        val parsed = admitSmt("""
            (declare-datatypes ((Option 1)) ((par (T) ((none) (some (field T))))))
            (assert (= (field (as none (Option Int))) 19))
            (assert (not (field (as none (Option Bool)))))
        """.trimIndent())
        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment

        val tables = retained(parsed, assignment) { values ->
            listOf(SmtSort.Int, SmtSort.Bool).map { sort ->
                values.value(smtSelectorInterpretationKey("field", SmtSort.Uninterpreted("Option", listOf(sort)), sort))
            }
        }

        assertIs<SmtValue.Integer>(assertIs<SmtValue.Function>(tables[0]).default)
        assertIs<SmtValue.Boolean>(assertIs<SmtValue.Function>(tables[1]).default)
    }

    @Test
    fun `wrong constructor selectors may return their own argument`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (assert (= (pred zero) zero))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `large finite field domains do not enumerate their entire cardinality`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-datatype Record ((record (field (Array (_ BitVec 129) Bool)))))
            (declare-const x Record)
            (declare-const y Record)
            (assert (distinct x y))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `unobserved selector ranks choose a stable typed interpretation`() {
        val parsed = admitSmt("""
            (declare-datatypes ((Option 1)) ((par (T) ((none) (some (field T))))))
            (declare-const x (Option Bool))
            (assert (= x (as none (Option Bool))))
        """.trimIndent())
        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment

        val interpretation = retained(parsed, assignment) { values ->
            smtUnobservedSelectorInterpretation(requireNotNull(parsed.originalSource?.typed?.datatypes), "field",
                SmtSort.Uninterpreted("Option", listOf(SmtSort.Int)), SmtSort.Int, values)
        }

        assertEquals(SmtValue.Function(listOf(SmtSort.Uninterpreted("Option", listOf(SmtSort.Int))),
            emptyList(), SmtValue.Integer("0")), interpretation)
    }

    @Test
    fun `single constructor selector queries retain fields on observed and fresh values`() {
        val parsed = admitSmt("""
            (declare-datatype Box ((box (field Bool))))
            (declare-const x Box)
            (assert (field x))
        """.trimIndent())
        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment

        val model = parsed.reconstructSessionModel(assignment)

        assertEquals("true", model.evaluate(SExprReader("(field x)").readAll().single()))
        assertEquals("false", model.evaluate(SExprReader("(field (box false))").readAll().single()))
    }

    @Test
    fun `real constructor fields retain exact rational values`() {
        val parsed = admitSmt("""
            (declare-datatype Box ((box (field Real))))
            (declare-const x Box)
            (assert (= x (box (/ 1.0 2.0))))
        """.trimIndent())

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(unseeded)).assignment
        val model = parsed.reconstructModel(assignment)

        assertEquals("(box (/ 1.0 2.0))", model.values.single().second.toSmtLib())
    }

    @Test
    fun `non well founded datatype declarations are rejected`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(declare-datatype Empty ((loop (next Empty))))")
        }
    }

    @Test
    fun `nested occurrences of a mutually declared datatype are rejected`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(declare-datatype Invalid ((empty) (node (field (Array Bool Invalid)))))")
        }
    }

    @Test
    fun `qualified indexed testers retain their datatype rank`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-datatype Option ((none) (some (value Int))))
            (assert ((as (_ is some) Bool) (some 7)))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `numeric literals do not resolve quoted numeric symbols`() {
        assertSolves<OpenTheoryResult.Sat>("""
            (declare-datatype Box ((box (field Int))))
            (declare-const |1| Int)
            (assert (= |1| 9))
            (assert (= (field (box 1)) 1))
        """.trimIndent(), unseeded)
    }

    @Test
    fun `source checking withholds a rejected datatype assignment`() {
        val parsed = admitSmt("(declare-datatype Nat ((zero) (succ (pred Nat)))) " +
            "(declare-const x Nat) (assert (= x zero))")
        var checks = 0
        val rejected = parsed.copy(sourceChecks = parsed.sourceChecks + SmtSourceCheck { values ->
            assertIs<SmtValue.Application>(values.value("x"))
            checks++
            false
        }).withSourceWitnessValidation()

        val result = rejected.solveThroughSetup(unseeded)

        assertIs<OpenTheoryResult.Unknown>(result)
        assertTrue(checks > 0)
    }

    @Test
    fun `datatype exposure handles deep arithmetic fields iteratively`() {
        val expression = "(+ 1 ".repeat(3000) + "0" + ")".repeat(3000)
        val script = "(declare-datatype Box ((box (field Int)))) (assert (= (field (box $expression)) 3000))"
        val input = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)

        val result = exposeSmtGroundDatatypes(input, ExecutionControl.Never)

        assertTrue(result.datatypes!!.shapes.isNotEmpty())
    }

    @Test
    fun `deep constructor models render without recursive traversal`() {
        var value: SmtValue = SmtValue.Application("zero", emptyList())
        repeat(5000) { value = SmtValue.Application("succ", listOf(value)) }

        val rendered = value.toSmtLib()

        assertEquals(5000, rendered.count { it == '(' })
        assertTrue(rendered.startsWith("(succ (succ "))
    }

    @Test
    fun `datatype exposure observes cancellation`() {
        val input = captureSmtSource(SExprReader("(declare-datatype Nat ((zero) (succ (pred Nat))))").readAll(),
            ExecutionControl.Never)

        assertFailsWith<PolynomialSourceInterrupted> {
            exposeSmtGroundDatatypes(input, ExecutionControl(Cancellation { true }))
        }
    }

    @Test
    fun `datatype field capture rejects partial real log expressions`() {
        val source = """
            (declare-datatype Box ((box (field Real))))
            (assert (= (ite true (box 1.0) (box (log 0.0))) (box 1.0)))
        """.trimIndent()

        assertFailsWith<UnsupportedSmtException> {
            admitSmt(source)
        }
    }

    @Test
    fun `nested shared lets and nullary definitions with datatypes stay linear`() {
        val depth = 28
        val script = buildString {
            appendLine("(declare-datatype Box ((box (val Int))))")
            appendLine("(declare-const b Box)")
            appendLine("(declare-const p Bool)")
            appendLine("(define-fun d0 () Bool (or p (= (val b) 1)))")
            for (i in 1..depth) appendLine("(define-fun d$i () Bool (and d${i - 1} d${i - 1}))")
            append("(assert ")
            for (i in 0 until depth) {
                val rhs = if (i == 0) "(or p (= (val b) 1))" else "(and x${i - 1} x${i - 1})"
                append("(let ((x$i $rhs)) ")
            }
            append("(and x${depth - 1} d$depth)")
            repeat(depth) { append(')') }
            appendLine(")")
        }

        var work = 0L
        val cancellation = ExecutionControl(Cancellation { work >= 100_000L }, WorkMeter { work += it })
        val parsed = admitSmt(script, cancellation = cancellation)

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `bitvector functions beside datatypes solve without quadratic congruence on distinct literals`() {
        val script = buildString {
            appendLine("(declare-datatype Tag ((a) (b)))")
            appendLine("(declare-const t Tag)")
            appendLine("(declare-fun h ((_ BitVec 256)) (_ BitVec 256))")
            appendLine("(assert (= t a))")
            for (i in 0 until 20) {
                appendLine("(assert (= (h (_ bv$i 256)) (_ bv${i + 1} 256)))")
            }
        }

        val parsed = admitSmt(script)

        val sat = assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
        assertEquals(
            SmtValue.Application("a", emptyList()),
            parsed.reconstructModel(sat.assignment).values.first().second,
        )
    }

    @Test
    fun `passthrough function declarations beside datatypes expand sort aliases`() {
        val parsed = admitSmt(
            """
            (declare-datatype Tag ((tag)))
            (define-sort W () (_ BitVec 8))
            (declare-fun f (W) W)
            (assert (= (f #x00) #x01))
            """.trimIndent(),
        )

        val sat = assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
        val model = parsed.reconstructModel(sat.assignment)
        val fValue = assertIs<SmtValue.Function>(model.values.single { it.first.name == "f" }.second)
        assertEquals(SmtValue.BitVector("00000001"), fValue.entries.single().second)
    }

    private fun <T> retained(parsed: SmtLibProblem, assignment: OpenTheoryAssignment,
        action: (SmtModelValues) -> T): T = withSmtModelValues(parsed, assignment::boolValue, assignment::intValue,
        { assignment.smtRealValue(it, ExecutionControl.Never) }, ExecutionControl.Never,
        { assignment.smtExactRealValue(it, ExecutionControl.Never) }) { values, _ -> action(values) }
}
