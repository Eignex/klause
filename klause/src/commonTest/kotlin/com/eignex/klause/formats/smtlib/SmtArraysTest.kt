package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtArraysTest {
    @Test
    fun `store should replace the selected value at its index`() {
        val source = source("(declare-const a (Array Bool Bool)) " +
            "(assert (not (select (store a true true) true)))")

        val result = source.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `store should retain values at other indexes`() {
        val source = source("(declare-const a (Array Bool Bool)) (assert (select a false)) " +
            "(assert (not (select (store a true false) false)))")

        val result = source.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `equal arrays should agree at every represented index`() {
        val source = source("(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool)) " +
            "(assert (= a b)) (assert (distinct (select a false) (select b false)))")

        val result = source.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `independent arrays should reconstruct only their own reads`() {
        val source = source("(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool)) " +
            "(assert (select a true)) (assert (select b false))")

        val model = source.reconstructModel(source.satisfyingAssignment())

        val a = assertIs<SmtValue.Array>(model.values.single { it.first.name == "a" }.second)
        assertEquals(listOf(SmtValue.Boolean(true) to SmtValue.Boolean(true)), a.entries)
    }

    @Test
    fun `nested disequality should witness a difference at an unobserved inner index`() {
        val source = source("(declare-const a (Array Bool (Array Bool Bool))) " +
            "(declare-const b (Array Bool (Array Bool Bool))) (assert (distinct a b)) " +
            "(assert (= (select a false) (select b false))) " +
            "(assert (= (select (select a true) false) (select (select b true) false)))")

        val model = source.reconstructModel(source.satisfyingAssignment())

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
        val invocation = prepareSource(source.source)
        val models = ArrayList<SmtSourceModel>()

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            finiteRequest = {
                FiniteSolveRequest(it, SourceFiniteControls.Backtrack(BacktrackParams(randomSeed = 0L)))
            }),
            SourceExecutionCallbacks(
                finite = FiniteSolveCallbacks({ models += source.reconstructModel(it) }, {})))

        val completed = assertIs<FiniteSolveOutcome.Completed>(
            assertFinite(result).outcome)
        assertEquals(FiniteSolveVerdict.SAT, completed.verdict)
        val array = assertIs<SmtValue.Array>(models.single().values.single().second)
        assertEquals(SmtValue.Boolean(false), array.entries.last { it.first == SmtValue.Boolean(false) }.second)
    }

    @Test
    fun `array indexes should respect extensional equality`() {
        val source = source("(declare-const a (Array (Array Bool Bool) Bool)) " +
            "(declare-const i (Array Bool Bool)) (declare-const j (Array Bool Bool)) " +
            "(assert (= i j)) (assert (select a i)) (assert (not (select a j)))")

        val result = source.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `functions should agree on extensionally equal array arguments`() {
        val source = source("(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool)) " +
            "(declare-fun p ((Array Bool Bool)) Bool) (assert (= a b)) " +
            "(assert (p a)) (assert (not (p b)))")

        val result = source.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `array integer elements should not receive scalar declaration overrides`() {
        val source = admitSmt("(declare-const a (Array Bool Int)) (assert (= (select a true) 100))", 0, 2)

        val model = source.reconstructModel({ true }, { "100" }, { "0.0" })

        val array = assertIs<SmtValue.Array>(model.values.single().second)
        assertEquals(SmtValue.Integer("100"), array.entries.single().second)
        assertTrue(source.intVarNames.isEmpty())
    }

    @Test
    fun `quoted numeral symbols should retain their values beside literal array stores`() {
        val source = source("(declare-const a (Array Int Bool)) (declare-const |0| Int) " +
            "(assert (= |0| 1)) (assert (not (select a 0))) (assert (select (store a 0 true) 0))")

        val model = source.reconstructModel(source.satisfyingAssignment())

        assertEquals(SmtValue.Integer("1"), model.values.single { it.first.name == "|0|" }.second)
        val array = assertIs<SmtValue.Array>(model.values.single { it.first.name == "a" }.second)
        assertEquals(SmtValue.Integer("0"), array.entries.single().first)
    }

    @Test
    fun `bitvector stores should reconstruct source words without address enumeration`() {
        val source = source("(declare-const a (Array (_ BitVec 2) (_ BitVec 3))) " +
            "(assert (distinct (select a #b01) #b101)) " +
            "(assert (= (select (store a #b01 #b101) #b01) #b101))")

        val model = source.reconstructModel(source.satisfyingAssignment())

        val array = assertIs<SmtValue.Array>(model.values.single().second)
        assertTrue(array.entries.all { (it.first as SmtValue.BitVector).bits.length == 2 })
        assertTrue(array.entries.last { it.first == SmtValue.BitVector("01") }.second != SmtValue.BitVector("101"))
    }

    @Test
    fun `wide bitvector indexes should admit total source values from finite reads`() {
        val source = source("(declare-const a (Array (_ BitVec 64) Bool)) " +
            "(assert (not (select a #x0000000000000000)))")

        val model = source.reconstructModel(source.satisfyingAssignment())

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
    fun `a read should find the store at its own offset in a chain`() {
        val stores = (0 until 8).fold("m") { chain, i -> "(store $chain (bvadd p #x0$i) #x1$i)" }

        val source = source(
            "(declare-const m (Array (_ BitVec 8) (_ BitVec 8))) (declare-const p (_ BitVec 8)) " +
                "(assert (distinct (select $stores (bvadd p #x05)) #x15))",
        )

        assertIs<OpenTheoryResult.Unsat>(source.solveSource())
    }

    @Test
    fun `extensional equality over stores should still enforce underlying base reads`() {
        val source = source(
            "(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) " +
                "(assert (= (store a 0 1) (store b 0 1))) " +
                "(assert (= (select a 5) 10)) (assert (= (select b 5) 20))",
        )

        val result = source.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `a store into an element of a nested array should be read back through later stores`() {
        val source = source(
            "(declare-const m (Array Int (Array Int Int))) (declare-const b Int) (declare-const c Int) " +
                "(declare-const o Int) (declare-const v Int) (assert (distinct b c)) " +
                "(assert (let ((n (store m b (store (select m b) o v)))) " +
                "(let ((k (store n c (store (select n c) o 0)))) (distinct (select (select k b) o) v))))",
        )

        assertIs<OpenTheoryResult.Unsat>(source.solveSource())
    }

    @Test
    fun `conditional store equalities with shared subtrees should inspect branch writes`() {
        val source = source(
            "(declare-const m (Array Int Int)) (declare-const c1 Bool) (declare-const c2 Bool) " +
                "(assert c1) (assert (not c2)) (assert (= (select m 0) 1)) " +
                "(assert (= (ite c1 (store m 0 2) m) (ite c2 (store m 0 2) m)))",
        )

        val result = source.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `same root store disequality should reconstruct differing models`() {
        val source = source(
            "(declare-const m (Array Int Int)) (declare-const k Int) " +
                "(assert (distinct m (store m k 7)))",
        )

        val model = source.reconstructModel(source.satisfyingAssignment())

        val m = assertIs<SmtValue.Array>(model.values.single { it.first.name == "m" }.second)
        val k = assertIs<SmtValue.Integer>(model.values.single { it.first.name == "k" }.second)
        val atK = m.entries.lastOrNull { it.first == k }?.second ?: m.default
        assertTrue(atK != SmtValue.Integer("7"))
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

        val model = source.reconstructModel(source.satisfyingAssignment())

        val m = assertIs<SmtValue.Array>(model.values.single { it.first.name == "m" }.second)
        val b1 = assertIs<SmtValue.Integer>(model.values.single { it.first.name == "b1" }.second)
        val inner = assertIs<SmtValue.Array>(m.entries.last { it.first == b1 }.second)
        assertEquals(SmtValue.Integer("11"), inner.entries.last { it.first == SmtValue.Integer("0") }.second)
        assertEquals(SmtValue.Integer("22"), inner.entries.last { it.first == SmtValue.Integer("1") }.second)
    }

    @Test
    fun `arrays that each assertion defines from the last should keep an early store`() {
        val script = buildString {
            appendLine("(declare-const m0 (Array Int Int))")
            repeat(6) { i ->
                appendLine("(declare-const m${i + 1} (Array Int Int))")
                appendLine("(assert (= m${i + 1} (store m$i $i ${i + 10})))")
            }
            appendLine("(assert (distinct (select m6 0) 10))")
        }

        assertIs<OpenTheoryResult.Unsat>(source(script).solveSource())
    }

    @Test
    fun `conflicting ssa array equalities should remain unsatisfiable`() {
        val source = source(
            "(declare-const m0 (Array Int Int)) (declare-const m1 (Array Int Int)) " +
                "(assert (= m1 (store m0 0 1))) (assert (= m1 (store m0 0 2)))",
        )

        val result = source.solveSource()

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

        val model = source.reconstructModel(source.satisfyingAssignment())

        val b = assertIs<SmtValue.Array>(model.values.single { it.first.name == "b" }.second)
        assertEquals(SmtValue.Boolean(true), b.entries.last { it.first == SmtValue.Boolean(false) }.second)
    }

    @Test
    fun `distinct indexes should allow a different element each`() {
        val count = 12
        val source = source(
            buildString {
                appendLine("(declare-const a (Array Int Int))")
                repeat(count) { appendLine("(declare-const k$it Int) (assert (= (select a k$it) $it))") }
                appendLine((0 until count).joinToString(" ", "(assert (distinct ", "))") { "k$it" })
            },
        )

        val model = source.reconstructModel(source.satisfyingAssignment())

        val array = assertIs<SmtValue.Array>(model.values.single { it.first.name == "a" }.second)
        assertEquals(count, array.entries.map { it.first }.toSet().size)
    }

    @Test
    fun `many reads over a small index should agree at equal indexes`() {
        val script = buildString {
            appendLine("(declare-const a (Array (_ BitVec 3) (_ BitVec 4)))")
            repeat(24) { i ->
                appendLine("(declare-const k$i (_ BitVec 3))")
                appendLine("(assert (= (select a k$i) (_ bv${i % 16} 4)))")
            }
            appendLine("(assert (= k0 k23))")
        }

        assertIs<OpenTheoryResult.Unsat>(source(script).solveSource())
    }

    @Test
    fun `nested arrays should agree at equal outer indexes where they are equal`() {
        val script = """
            (declare-const a (Array Bool (Array Bool Bool)))
            (declare-const b (Array Bool (Array Bool Bool)))
            (declare-const i Bool)
            (declare-const j Bool)
            (assert (= i j))
            (assert (select (select a i) false))
            (assert (not (select (select b j) false)))
            (assert (or (= a b) false))
        """.trimIndent()

        assertIs<OpenTheoryResult.Unsat>(source(script).solveSource())
    }

    private fun source(script: String): SmtLibProblem = admitSmt(script)
}
