package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class SmtBitVectorExportTest {
    @Test
    fun `an operation the live session defers should be in the clauses`() {
        val parsed = admitSmt(
            "(declare-const x (_ BitVec 20)) (declare-const y (_ BitVec 20)) " +
                "(assert (= ((_ extract 0 0) (bvmul x y)) #b1)) (assert (= ((_ extract 0 0) x) #b0))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a wide division should be in the clauses`() {
        val parsed = admitSmt(
            "(declare-const x (_ BitVec 20)) (declare-const y (_ BitVec 20)) " +
                "(assert (= (bvudiv x y) #x00007)) (assert (= x #x0002a)) (assert (= y #x00006))",
        )

        val model = parsed.reconstructModel(parsed.satisfyingAssignment())

        assertEquals(listOf("101010", "110").map { SmtValue.BitVector(it.padStart(20, '0')) },
            model.values.map { it.second })
    }

    @Test
    fun `a wide product should be read back to its factor`() {
        val parsed = admitSmt(
            "(declare-const x (_ BitVec 20)) (assert (= (bvmul x #x00007) #x00023))",
        )

        val model = parsed.reconstructModel(parsed.satisfyingAssignment())

        assertEquals(SmtValue.BitVector("101".padStart(20, '0')), model.values.single().second)
    }

    @Test
    fun `an assertion should reject a model with a flipped bit`() {
        val parsed = admitSmt(
            "(declare-const x (_ BitVec 4)) (declare-const y (_ BitVec 4)) (assert (= (bvadd x y) #b0110)) " +
                "(assert (= x #b0010))",
        )
        val assignment = parsed.satisfyingAssignment()
        val word = assertIs<SmtReconstruction.Bits>(parsed.sourceBindings.last().reconstruction)
        val flipped = parsed.encodingBoolVarNames.getValue(word.names.first())

        assertFailsWith<SmtSourceWitnessRejected> {
            parsed.reconstructModel(
                { assignment.boolValue(it) != (it == flipped) },
                { error("no integer") },
                { error("no real") },
            )
        }
    }

    @Test
    fun `contradictory constants should refute the problem`() {
        val parsed = admitSmt("(declare-const x (_ BitVec 4)) (assert (= x #b0011)) (assert (= x #b0111))")

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `the assumptions of a query should constrain the problem`() {
        val parsed = admitSmt(
            "(declare-const p Bool) (declare-const x (_ BitVec 4)) (assert (=> p (= x #b0011))) " +
                "(check-sat-assuming (p (= ((_ extract 3 3) x) #b1)))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `words read from an array should keep the array axioms`() {
        val parsed = admitSmt(
            "(declare-const a (Array (_ BitVec 20) (_ BitVec 20))) (declare-const i (_ BitVec 20)) " +
                "(declare-const j (_ BitVec 20)) (assert (= i j)) " +
                "(assert (= ((_ extract 0 0) (bvmul (select a i) (select a i))) #b1)) " +
                "(assert (= ((_ extract 0 0) (select a j)) #b0))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a word equality under a premise should need no gate`() {
        val declarations = "(declare-const p Bool) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) "

        val plain = admitSmt(declarations)
        val conditional = admitSmt("$declarations (assert (=> p (= x y)))")

        assertEquals(plain.model.numBoolVars, conditional.model.numBoolVars)
    }

    @Test
    fun `a word equality under a premise should hold with the premise`() {
        val parsed = admitSmt(
            "(declare-const p Bool) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) " +
                "(assert (=> p (= x y))) (assert (bvult x y)) (assert p)",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a word equality under a premise should be free without the premise`() {
        val parsed = admitSmt(
            "(declare-const p Bool) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) " +
                "(assert (=> p (= x y))) (assert (bvult x y))",
        )

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `a repeated word equality should share its gates`() {
        val declarations = "(declare-const p Bool) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) "
        val once = "(assert (=> (= x y) p)) "

        val single = admitSmt(declarations + once)
        val repeated = admitSmt("$declarations $once (assert (=> (= y x) (not p)))")

        assertEquals(single.model.numBoolVars, repeated.model.numBoolVars)
    }
}
