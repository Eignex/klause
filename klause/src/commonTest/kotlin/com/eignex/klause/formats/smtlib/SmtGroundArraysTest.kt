package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceFiniteControls
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtGroundArraysTest {
    @Test
    fun `store should replace the selected value at its index`() {
        val source = source("(declare-const a (Array Bool Bool)) " +
            "(assert (not (select (store a true true) true)))")

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `store should retain values at other indexes`() {
        val source = source("(declare-const a (Array Bool Bool)) (assert (select a false)) " +
            "(assert (not (select (store a true false) false)))")

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `equal arrays should agree at every represented index`() {
        val source = source("(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool)) " +
            "(assert (= a b)) (assert (distinct (select a false) (select b false)))")

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `independent arrays should reconstruct only their own reads`() {
        val source = source("(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool)) " +
            "(assert (select a true)) (assert (select b false))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        val a = assertIs<SmtValue.Array>(model.values.single { it.first.name == "a" }.second)
        assertEquals(listOf(SmtValue.Boolean(true) to SmtValue.Boolean(true)), a.entries)
    }

    @Test
    fun `nested equality should connect reads that precede its discovery`() {
        val source = source("(declare-const a (Array Bool (Array Bool Bool))) " +
            "(declare-const i Bool) (declare-const j Bool) (assert (= i j)) " +
            "(assert (select (select a i) false)) (assert (not (select (select a j) false)))")

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `nested read agreement should close within its work allowance`() {
        val script = buildString {
            appendLine("(declare-const a (Array Int (Array Int Int)))")
            appendLine("(declare-const b (Array Int (Array Int Int)))")
            repeat(8) { i ->
                appendLine("(declare-const i$i Int)")
                appendLine("(assert (= (select (select a i$i) 0) 0))")
            }
            appendLine("(assert (= a b))")
        }
        val input = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 5_000 }, WorkMeter { work += it })

        reduceSmtGroundArrays(input, control)

        assertTrue(work < 5_000)
    }

    @Test
    fun `nested disequality should witness a difference at an unobserved inner index`() {
        val source = source("(declare-const a (Array Bool (Array Bool Bool))) " +
            "(declare-const b (Array Bool (Array Bool Bool))) (assert (distinct a b)) " +
            "(assert (= (select a false) (select b false))) " +
            "(assert (= (select (select a true) false) (select (select b true) false)))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        val index = SmtValue.Boolean(true)
        fun SmtValue.atTrue(): SmtValue {
            val array = assertIs<SmtValue.Array>(this)
            return array.entries.lastOrNull { it.first == index }?.second ?: array.default
        }
        val a = model.values.single { it.first.name == "a" }.second
        val b = model.values.single { it.first.name == "b" }.second
        assertTrue(a.atTrue().atTrue() != b.atTrue().atTrue())
    }

    @Test
    fun `array equality under negation should reject equal total witnesses`() {
        val source = source("(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool)) " +
            "(assert (not (= a b)))")

        assertFailsWith<IllegalArgumentException> {
            source.reconstructModel({ false }, { "0" }, { "0.0" })
        }
    }

    @Test
    fun `invalid array witnesses should withhold source publication authority`() {
        val source = source("(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool)) " +
            "(assert (distinct a b))")
        val sample = Sample(BooleanArray(source.model.numBoolVars), longArrayOf())

        val checked = source.source.witnessValidators.single().validate(OpenTheoryAssignment.Sampled(sample),
            ExecutionControl.Never)

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `unused array functions should reconstruct a total typed default`() {
        val source = source("(declare-fun f (Bool) (Array Bool Bool))")

        val model = source.reconstructModel({ false }, { "0" }, { "0.0" })

        val function = assertIs<SmtValue.Function>(model.values.single().second)
        val array = assertIs<SmtValue.Array>(function.default)
        assertEquals(SmtValue.Boolean(false), array.default)
        assertTrue(model.toSmtLib().contains("(as const (Array Bool Bool))"))
        assertEquals(listOf("f"), model.values.map { it.first.name })
    }

    @Test
    fun `array conditionals should retain their selected branch`() {
        val source = source("(declare-const a (Array Bool Bool)) (assert (not (select a false))) " +
            "(assert (select (ite true (store a false true) a) false))")
        val invocation = SourceSetup.prepare(SourceSetupRequest(source.source, ExecutionOperation.SATISFY,
            FiniteEngine.BACKTRACK))
        val models = ArrayList<SmtSourceModel>()

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            finiteRequest = { FiniteSolveRequest(it, SourceFiniteControls.Backtrack(BacktrackParams())) }),
            SourceExecutionCallbacks(
                finite = FiniteSolveCallbacks({ models += source.reconstructModel(it) }, {})))

        val completed = assertIs<FiniteSolveOutcome.Completed>(
            assertIs<SourceExecutionResult.Finite>(result).result.outcome)
        assertEquals(FiniteSolveVerdict.SAT, completed.verdict)
        val array = assertIs<SmtValue.Array>(models.single().values.single().second)
        assertEquals(SmtValue.Boolean(false), array.entries.last { it.first == SmtValue.Boolean(false) }.second)
    }

    @Test
    fun `array elements should retain nested store reads`() {
        val source = source("(declare-const a (Array Bool (Array Bool Bool))) " +
            "(declare-const b (Array Bool Bool)) (assert (select b false)) " +
            "(assert (not (select (select (store a true b) true) false)))")

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `array indexes should respect extensional equality`() {
        val source = source("(declare-const a (Array (Array Bool Bool) Bool)) " +
            "(declare-const i (Array Bool Bool)) (declare-const j (Array Bool Bool)) " +
            "(assert (= i j)) (assert (select a i)) (assert (not (select a j)))")

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `uninterpreted indexes should retain scalar identity constraints`() {
        val source = source("(declare-sort U 0) (declare-const a (Array U Bool)) " +
            "(declare-const i U) (declare-const j U) (assert (= i j)) " +
            "(assert (select a i)) (assert (not (select a j)))")

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `functions should agree on extensionally equal array arguments`() {
        val source = source("(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool)) " +
            "(declare-fun p ((Array Bool Bool)) Bool) (assert (= a b)) " +
            "(assert (p a)) (assert (not (p b)))")

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `array integer elements should not receive scalar declaration overrides`() {
        val source = SmtLib.parse("(declare-const a (Array Bool Int)) (assert (= (select a true) 100))", 0, 2)

        val model = source.reconstructModel({ true }, { "100" }, { "0.0" })

        val array = assertIs<SmtValue.Array>(model.values.single().second)
        assertEquals(SmtValue.Integer("100"), array.entries.single().second)
        assertTrue(source.intVarNames.isEmpty())
    }

    @Test
    fun `quoted numeral symbols should retain their values beside literal array stores`() {
        val source = source("(declare-const a (Array Int Bool)) (declare-const |0| Int) " +
            "(assert (= |0| 1)) (assert (not (select a 0))) (assert (select (store a 0 true) 0))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        assertEquals(SmtValue.Integer("1"), model.values.single { it.first.name == "|0|" }.second)
        val array = assertIs<SmtValue.Array>(model.values.single { it.first.name == "a" }.second)
        assertEquals(SmtValue.Integer("0"), array.entries.single().first)
    }

    @Test
    fun `qualified array conditionals should reconstruct productive source models`() {
        val source = source("(declare-const a (Array Bool Bool)) (assert (not (select a true))) " +
            "(assert ((as select Bool) ((as ite (Array Bool Bool)) true " +
            "((as store (Array Bool Bool)) a true true) a) true))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        val array = assertIs<SmtValue.Array>(model.values.single().second)
        assertEquals(SmtValue.Boolean(false), array.entries.last { it.first == SmtValue.Boolean(true) }.second)
    }

    @Test
    fun `bitvector stores should reconstruct source words without address enumeration`() {
        val source = source("(declare-const a (Array (_ BitVec 2) (_ BitVec 3))) " +
            "(assert (distinct (select a #b01) #b101)) " +
            "(assert (= (select (store a #b01 #b101) #b01) #b101))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        val array = assertIs<SmtValue.Array>(model.values.single().second)
        assertTrue(array.entries.all { (it.first as SmtValue.BitVector).bits.length == 2 })
        assertTrue(array.entries.last { it.first == SmtValue.BitVector("01") }.second != SmtValue.BitVector("101"))
    }

    @Test
    fun `wide bitvector indexes should admit total source values from finite reads`() {
        val source = source("(declare-const a (Array (_ BitVec 64) Bool)) " +
            "(assert (not (select a #x0000000000000000)))")

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        val array = assertIs<SmtValue.Array>(model.values.single().second)
        assertEquals(listOf(SmtValue.BitVector("0".repeat(64)) to SmtValue.Boolean(false)), array.entries)
    }

    @Test
    fun `polymorphic array instances should preserve separate reconstruction keys`() {
        val source = source("(declare-sort-parameter A) (declare-const a A) " +
            "(assert (= (as a (Array Bool Bool)) (as a (Array Bool Bool)))) " +
            "(assert (= (as a (Array Int Int)) (as a (Array Int Int))))")

        val model = source.reconstructModel({ true }, { "0" }, { "0.0" })

        assertEquals(setOf(SmtSort.Array(SmtSort.Bool, SmtSort.Bool), SmtSort.Array(SmtSort.Int, SmtSort.Int)),
            model.values.map { it.first.result }.toSet())
        assertTrue(model.values.all { it.first.name == "a" && it.second is SmtValue.Array })
    }

    @Test
    fun `offset bitvector reads and store chains without equality should stay linear`() {
        val script = buildString {
            appendLine("(declare-const m (Array (_ BitVec 32) (_ BitVec 8)))")
            appendLine("(declare-const p (_ BitVec 32))")
            var current = "m"
            repeat(64) { i ->
                val hex = i.toString(16).padStart(8, '0')
                current = "(store $current (bvadd p #x$hex) #x${(i and 0xff).toString(16).padStart(2, '0')})"
            }
            appendLine("(assert (= (select $current (bvadd p #x00000010)) #x10))")
            appendLine("(assert (= (select m (bvadd p #x00000040)) #x00))")
        }
        val input = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 10_000 }, WorkMeter { work += it })

        val reduced = reduceSmtGroundArrays(input, control)

        assertTrue(work < 10_000)
        assertTrue(reduced.commands.size < 400)
    }

    @Test
    fun `extensional equality over stores should still enforce underlying base reads`() {
        val source = source(
            "(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) " +
                "(assert (= (store a 0 1) (store b 0 1))) " +
                "(assert (= (select a 5) 10)) (assert (= (select b 5) 20))",
        )

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `nested store and select chains should stay bounded without agreement blowup`() {
        val script = buildString {
            appendLine("(declare-const m0 (Array Int (Array Int Int)))")
            repeat(24) { i ->
                appendLine("(declare-const b$i Int)")
                appendLine("(declare-const o$i Int)")
                appendLine("(declare-const v$i Int)")
            }
            append("(assert ")
            repeat(24) { i ->
                append("(let ((m${i + 1} (store m$i b$i (store (select m$i b$i) o$i v$i)))) ")
            }
            append("(= (select (select m24 b23) o23) v23)")
            repeat(24) { append(")") }
            appendLine(")")
        }
        val captured = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        val exposed = exposeSmtGroundFunctions(captured, ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 100_000 }, WorkMeter { work += it })

        val reduced = reduceSmtGroundArrays(exposed, control)

        assertTrue(work < 100_000)
        assertTrue(reduced.commands.size < 20_000)
    }

    @Test
    fun `same root store equalities should avoid fresh base witnesses`() {
        val script = buildString {
            appendLine("(declare-const m0 (Array (_ BitVec 32) (_ BitVec 8)))")
            appendLine("(declare-const p (_ BitVec 32))")
            append("(assert ")
            repeat(20) { i ->
                val hex = i.toString(16).padStart(8, '0')
                val v = (i and 0xff).toString(16).padStart(2, '0')
                append("(let ((m${i + 1} (store m$i (bvadd p #x$hex) #x$v))) ")
            }
            append("(and")
            for (i in 1..20) {
                for (j in i + 1..20) {
                    append(" (or (= m$i m$j) (not (= m$i m$j)))")
                }
            }
            append(")")
            repeat(20) { append(")") }
            appendLine(")")
        }
        val captured = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        val exposed = exposeSmtGroundFunctions(captured, ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 80_000 }, WorkMeter { work += it })

        val reduced = reduceSmtGroundArrays(exposed, control)

        assertTrue(work < 80_000)
        assertTrue(reduced.commands.size < 20_000)
    }

    @Test
    fun `conditional store equalities with shared subtrees should inspect branch writes`() {
        val source = source(
            "(declare-const m (Array Int Int)) (declare-const c1 Bool) (declare-const c2 Bool) " +
                "(assert c1) (assert (not c2)) (assert (= (select m 0) 1)) " +
                "(assert (= (ite c1 (store m 0 2) m) (ite c2 (store m 0 2) m)))",
        )

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `same root store disequality should reconstruct differing models`() {
        val source = source(
            "(declare-const m (Array Int Int)) (declare-const k Int) " +
                "(assert (distinct m (store m k 7)))",
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        val m = assertIs<SmtValue.Array>(model.values.single { it.first.name == "m" }.second)
        val k = assertIs<SmtValue.Integer>(model.values.single { it.first.name == "k" }.second)
        val atK = m.entries.lastOrNull { it.first == k }?.second ?: m.default
        assertTrue(atK != SmtValue.Integer("7"))
    }

    @Test
    fun `nested base reads without extensional equality should avoid cubic read expansion`() {
        val script = buildString {
            appendLine("(declare-const m (Array Int (Array Int Int)))")
            repeat(40) { i ->
                appendLine("(declare-const b$i Int)")
                appendLine("(declare-const o$i Int)")
                appendLine("(assert (= (select (select m b$i) o$i) $i))")
            }
        }
        val input = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 40_000 }, WorkMeter { work += it })

        val reduced = reduceSmtGroundArrays(input, control)

        assertTrue(work < 40_000)
        assertTrue(reduced.commands.size < 4_000)
    }

    @Test
    fun `nested base reads with equal outer indexes should reconstruct consistent inner arrays`() {
        val source = source(
            "(declare-const m (Array Int (Array Int Int))) " +
                "(declare-const b1 Int) (declare-const b2 Int) " +
                "(assert (= b1 b2)) " +
                "(assert (= (select (select m b1) 0) 11)) " +
                "(assert (= (select (select m b2) 1) 22))",
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        val m = assertIs<SmtValue.Array>(model.values.single { it.first.name == "m" }.second)
        val b1 = assertIs<SmtValue.Integer>(model.values.single { it.first.name == "b1" }.second)
        val inner = assertIs<SmtValue.Array>(m.entries.last { it.first == b1 }.second)
        assertEquals(SmtValue.Integer("11"), inner.entries.last { it.first == SmtValue.Integer("0") }.second)
        assertEquals(SmtValue.Integer("22"), inner.entries.last { it.first == SmtValue.Integer("1") }.second)
    }

    @Test
    fun `ssa declared array store chains should alias without extensional witness blowup`() {
        val script = buildString {
            appendLine("(declare-const m0 (Array Int (Array Int Int)))")
            repeat(30) { i ->
                appendLine("(declare-const m${i + 1} (Array Int (Array Int Int)))")
                appendLine("(declare-const b$i Int)")
                appendLine("(declare-const o$i Int)")
                appendLine("(declare-const v$i Int)")
                appendLine("(assert (= m${i + 1} (store m$i b$i (store (select m$i b$i) o$i v$i))))")
            }
            appendLine("(assert (= (select (select m30 b29) o29) v29))")
        }
        val input = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 120_000 }, WorkMeter { work += it })

        val reduced = reduceSmtGroundArrays(input, control)

        assertTrue(work < 120_000)
        assertTrue(reduced.commands.size < 25_000)
    }

    @Test
    fun `conflicting ssa array equalities should remain unsatisfiable`() {
        val source = source(
            "(declare-const m0 (Array Int Int)) (declare-const m1 (Array Int Int)) " +
                "(assert (= m1 (store m0 0 1))) (assert (= m1 (store m0 0 2)))",
        )

        val result = BacktrackSolver.source(source.model).solve()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `cyclic nested array equalities should reconstruct without cycles`() {
        val source = source(
            "(declare-const m0 (Array Bool (Array Bool Bool))) " +
                "(declare-const c (Array Bool (Array Bool Bool))) " +
                "(declare-const b (Array Bool Bool)) " +
                "(assert (= b (select c true))) " +
                "(assert (= c (store m0 true b))) " +
                "(assert (select b false))",
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model).solve()).assignment
        val model = source.reconstructModel(assignment)

        val b = assertIs<SmtValue.Array>(model.values.single { it.first.name == "b" }.second)
        assertEquals(SmtValue.Boolean(true), b.entries.last { it.first == SmtValue.Boolean(false) }.second)
    }

    @Test
    fun `top level distinct indexes should prune base array congruence`() {
        val script = buildString {
            appendLine("(declare-const a (Array Int Int))")
            repeat(60) { i -> appendLine("(declare-const k$i Int)") }
            append("(assert (distinct")
            repeat(60) { i -> append(" k$i") }
            appendLine("))")
            repeat(60) { i -> appendLine("(assert (= (select a k$i) $i))") }
        }
        val input = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 20_000 }, WorkMeter { work += it })

        val reduced = reduceSmtGroundArrays(input, control)

        assertTrue(work < 20_000)
        assertTrue(reduced.commands.size < 500)
    }

    @Test
    fun `cancellation should interrupt array closure before publication`() {
        val input = captureSmtSource(SExprReader("(declare-const a (Array Bool Bool))").readAll(),
            ExecutionControl.Never)

        assertFailsWith<PolynomialSourceInterrupted> {
            reduceSmtGroundArrays(input, ExecutionControl(Cancellation { true }))
        }
    }

    private fun source(script: String): SmtLibProblem = SmtLib.parse(script)
}
