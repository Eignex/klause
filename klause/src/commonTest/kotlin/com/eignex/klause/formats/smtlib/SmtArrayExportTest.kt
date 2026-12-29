package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

// Scripts with arrays whose problem comes from the clauses and rows of an incremental session.
class SmtArrayExportTest {
    @Test
    fun `a read should see a store at an equal index`() {
        assertUnsat("$INTEGERS $SAME_INDEX (assert (distinct (select (store a i 1) j) 1))")
    }

    @Test
    fun `a read should pass a store at another index`() {
        assertUnsat("$INTEGERS (assert (or (< i j) (< j i))) (assert (distinct (select (store a i 1) j) (select a j)))")
    }

    @Test
    fun `reads at equal indices should have one element`() {
        assertUnsat("$INTEGERS $SAME_INDEX (assert (distinct (select a i) (select a j)))")
    }

    @Test
    fun `a read should follow the chosen branch of a conditional array`() {
        assertUnsat(
            "$INTEGERS (declare-const p Bool) (declare-const q Bool) (assert (or p q)) (assert (=> q p)) " +
                "(assert (distinct (select (ite p (store a i 1) (store a i 2)) i) 1))",
        )
    }

    @Test
    fun `arrays that are equal under a premise should agree at every read`() {
        assertUnsat(
            "$INTEGERS (declare-const p Bool) (assert (or p (= a b))) (assert (or (not p) (= a b))) " +
                "(assert (distinct (select a i) (select b i)))",
        )
    }

    @Test
    fun `arrays without a differing element should be equal`() {
        assertUnsat(
            "(declare-const a (Array Bool Int)) (declare-const b (Array Bool Int)) (assert (distinct a b)) " +
                "(assert (= (select a true) (select b true))) (assert (= (select a false) (select b false)))",
        )
    }

    @Test
    fun `a store that changes nothing should give the same array`() {
        assertUnsat("$INTEGERS (assert (= (select a i) 7)) (assert (distinct a (store a i 7)))")
    }

    @Test
    fun `elements of nested arrays at equal indices should be equal`() {
        assertUnsat(
            "(declare-const m (Array Int (Array Int Int))) (declare-const k Int) (declare-const l Int) " +
                "$INTEGERS $SAME_INDEX (assert (and (<= k l) (<= l k))) " +
                "(assert (distinct (select (select m i) k) (select (select m j) l)))",
        )
    }

    @Test
    fun `an array held at two equal indices should carry its equalities to both`() {
        assertUnsat(
            "(declare-const m (Array Int (Array Int Int))) (declare-const p Bool) $INTEGERS $SAME_INDEX " +
                "(assert (or p (= (select m i) b))) (assert (or (not p) (= (select m i) b))) " +
                "(assert (distinct (select (select m j) 4) (select b 4)))",
        )
    }

    @Test
    fun `arrays that are equal as an index should select one element`() {
        assertUnsat(
            "(declare-const m (Array (Array Bool Bool) Int)) (declare-const x (Array Bool Bool)) " +
                "(declare-const y (Array Bool Bool)) (assert (= (select x true) (select y true))) " +
                "(assert (= (select x false) (select y false))) (assert (distinct (select m x) (select m y)))",
        )
    }

    @Test
    fun `functions should map equal arrays to equal results`() {
        assertUnsat(
            "$INTEGERS (declare-fun f ((Array Int Int)) Int) $SAME_INDEX " +
                "(assert (distinct (f (store a i 1)) (f (store a j 1))))",
        )
    }

    @Test
    fun `functions should map equal arguments to equal arrays`() {
        assertUnsat(
            "$INTEGERS (declare-fun g (Int) (Array Int Int)) $SAME_INDEX " +
                "(assert (distinct (select (g i) 3) (select (g j) 3)))",
        )
    }

    @Test
    fun `a constant array should hold its element everywhere`() {
        assertUnsat("$INTEGERS (assert (= a $ONES)) (assert (distinct (select a i) 1))")
    }

    @Test
    fun `constant arrays with different elements should differ where nothing is read`() {
        assertUnsat("$INTEGERS (assert (or (= $ONES ((as const (Array Int Int)) 2)) (= $ONES (store $ZEROS i 1))))")
    }

    @Test
    fun `stores at every index should leave nothing of a constant array`() {
        val parsed = export(BOTH_STORED)

        val values = parsed.modelValues()

        assertEquals(SmtValue.Integer("0"), values.getValue("x"))
        assertEquals(SmtValue.Integer("0"), values.getValue("y"))
    }

    @Test
    fun `stores at some indices should leave the rest of a constant array`() {
        assertUnsat(
            "(declare-const x Int) (assert (= ((as const (Array Bool Int)) 0) " +
                "(store ((as const (Array Bool Int)) 1) true x)))",
        )
    }

    @Test
    fun `a constant array over a sort of open size should be compared with no other`() {
        val script = "(declare-sort U 0) (declare-const u U) (declare-const v U) " +
            "(assert (distinct u v)) (assert (= (select ((as const (Array U Int)) 3) u) 3))"

        assertIs<OpenTheoryResult.Sat>(export(script).solveSource())
        assertFailsWith<UnsupportedSmtException> {
            export("$script (assert (= ((as const (Array U Int)) 0) (store ((as const (Array U Int)) 1) u 0)))")
        }
    }

    @Test
    fun `elements of a free sort should have a value each`() {
        val parsed = export(
            "(declare-sort U 0) (declare-const a (Array Int U)) " +
                "(assert (distinct (select a 0) (select a 1) (select a 2)))",
        )

        val array = assertIs<SmtValue.Array>(parsed.modelValues().getValue("a"))

        assertEquals(3, array.entries.map { it.second }.toSet().size)
    }

    @Test
    fun `addresses at different offsets should need no comparison`() {
        val script = "(declare-const a (Array (_ BitVec 8) (_ BitVec 8))) (declare-const p (_ BitVec 8)) " +
            "(declare-const q (_ BitVec 8)) (assert (= (select a (bvadd p #x01)) #x05)) "

        val unrelated = export("$script (assert (= (select a (bvadd (bvadd q #x04) #xfe)) #x06))")
        val related = export("$script (assert (= (select a (bvadd (bvadd p #x04) #xfe)) #x06))")

        assertTrue(related.model.factors.size < unrelated.model.factors.size)
        assertIs<OpenTheoryResult.Sat>(related.solveSource())
    }

    @Test
    fun `reads over a small index should share an element for each of its values`() {
        fun factors(reads: Int): Int = export(
            buildString {
                append("(declare-const a (Array (_ BitVec 2) (_ BitVec 4))) ")
                for (i in 0 until reads) {
                    append("(declare-const k$i (_ BitVec 2)) (declare-const v$i (_ BitVec 4)) ")
                    append("(assert (= (select a k$i) v$i)) ")
                }
            },
        ).model.factors.size

        assertTrue(factors(40) < 3 * factors(20))
    }

    @Test
    fun `an array that an assertion defines should cost no more than its definition`() {
        val defined = export("$INTEGERS (assert (= b (store a i 1))) (assert (= (select b j) 2))")
        val written = export("$INTEGERS (assert (= (select (store a i 1) j) 2))")

        assertEquals(written.model.factors.size, defined.model.factors.size)
        assertEquals(written.model.numBoolVars, defined.model.numBoolVars)
    }

    @Test
    fun `an array should be read back with its stores`() {
        val parsed = export("$INTEGERS (assert (= (select a 1) 5)) (assert (= b (store a 1 6)))")

        val values = parsed.modelValues()

        val one = SmtValue.Integer("1")
        val a = assertIs<SmtValue.Array>(values.getValue("a"))
        val b = assertIs<SmtValue.Array>(values.getValue("b"))
        assertEquals(SmtValue.Integer("5"), a.entries.last { it.first == one }.second)
        assertEquals(SmtValue.Integer("6"), b.entries.last { it.first == one }.second)
    }

    @Test
    fun `a constant array should be read back by its element`() {
        val parsed = export("$INTEGERS (assert (= b (store $ONES 4 9)))")

        val array = assertIs<SmtValue.Array>(parsed.modelValues().getValue("b"))

        assertEquals(SmtValue.Integer("1"), array.default)
        assertEquals(listOf<Pair<SmtValue, SmtValue>>(SmtValue.Integer("4") to SmtValue.Integer("9")), array.entries)
    }

    @Test
    fun `an array held at two equal indices should be read back with the elements of both`() {
        val parsed = export(
            "(declare-const m (Array Int (Array Int Int))) $INTEGERS $SAME_INDEX " +
                "(assert (= (select (select m i) 0) 11)) (assert (= (select (select m j) 1) 22))",
        )

        val values = parsed.modelValues()

        val m = assertIs<SmtValue.Array>(values.getValue("m"))
        val inner = assertIs<SmtValue.Array>(m.entries.last { it.first == values.getValue("i") }.second)
        val expected = mapOf<SmtValue, SmtValue>(
            SmtValue.Integer("0") to SmtValue.Integer("11"),
            SmtValue.Integer("1") to SmtValue.Integer("22"),
        )
        assertEquals(expected, inner.entries.toMap())
    }

    @Test
    fun `a witness that breaks an assertion over an array should be rejected`() {
        val parsed = export("$INTEGERS (assert (= (select a 3) 5))")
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
    fun `reads at irrational indices that are equal should agree`() {
        assertUnsat(
            "(declare-const a (Array Real Bool)) (declare-const x Real) (declare-const y Real) " +
                "(assert (= (* x x) 2.0)) (assert (> x 0.0)) (assert (= (* y y) 8.0)) (assert (> y 0.0)) " +
                "(assert (distinct (select a (* 2.0 x)) (select a y)))",
        )
    }

    @Test
    fun `reads at equal indices of a sort with arguments should agree`() {
        assertUnsat(
            "(declare-sort F 1) (declare-const a (Array (F Int) Int)) (declare-const i (F Int)) " +
                "(declare-const j (F Int)) (declare-const p Bool) (assert (or p (= i j))) " +
                "(assert (or (not p) (= i j))) (assert (distinct (select a i) (select a j)))",
        )
    }

    @Test
    fun `an irrational element should be read back from a witness`() {
        val parsed = export(
            "(declare-const a (Array Bool Real)) (declare-const x Real) (assert (= (select a true) x)) " +
                "(assert (= (* x x) 2.0)) (assert (= (select a false) (+ x 1.0)))",
        )

        val values = parsed.modelValues()

        val elements = assertIs<SmtValue.Array>(values.getValue("a")).entries.map { it.second.toSmtLib() }
        assertEquals(2, elements.toSet().size)
        assertTrue(elements.all { it.startsWith("(root-obj") })
    }

    private fun assertUnsat(script: String) {
        assertIs<OpenTheoryResult.Unsat>(export(script).solveSource())
    }

    private fun SmtLibProblem.modelValues(): Map<String, SmtValue> =
        reconstructModel(satisfyingAssignment()).values.associate { it.first.name to it.second }

    // Fails when the script would be reduced over its source terms instead.
    private fun export(script: String): SmtLibProblem = assertNotNull(exportOrNull(script), script)

    private fun exportOrNull(script: String): SmtLibProblem? = exportSmtBitVectors(
        captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never),
        ProblemSettings(),
        ExecutionControl.Never,
        smtLibSemantics.resolve(),
    )

    private companion object {
        const val INTEGERS = "(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) " +
            "(declare-const i Int) (declare-const j Int)"

        // An equality that only the solver finds.
        const val SAME_INDEX = "(assert (and (<= i j) (<= j i)))"
        const val ONES = "((as const (Array Int Int)) 1)"
        const val ZEROS = "((as const (Array Int Int)) 0)"
        const val BOTH_STORED = "(declare-const x Int) (declare-const y Int) " +
            "(assert (= ((as const (Array Bool Int)) 0) " +
            "(store (store ((as const (Array Bool Int)) 1) true x) false y)))"
    }
}
