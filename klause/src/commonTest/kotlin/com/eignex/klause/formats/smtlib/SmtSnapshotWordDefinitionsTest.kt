package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SmtSnapshotWordDefinitionsTest {
    @Test
    fun `a shared product defining fresh array reads should reconstruct within a small preparation budget`() {
        val script = """
            (declare-const x (_ BitVec 32))
            (declare-const a (Array (_ BitVec 8) (_ BitVec 16)))
            (assert (= x #x00010003))
            (assert (let ((p (bvmul x x)))
              (= (bvadd p p) (concat (select a #x01) (select a #x00)))))
        """.trimIndent()
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 8_000L }, WorkMeter { work += it })

        val problem = admitSmt(script, cancellation = control)
        val model = problem.reconstructModel(problem.satisfyingAssignment())

        val array = assertIs<SmtValue.Array>(model.values.single { it.first.name == "a" }.second)
        assertEquals(
            mapOf<SmtValue, SmtValue>(
                SmtValue.BitVector("00000001") to SmtValue.BitVector("0000000000001100"),
                SmtValue.BitVector("00000000") to SmtValue.BitVector("0000000000010010"),
            ),
            array.entries.toMap(),
        )
    }

    @Test
    fun `a repeated read cannot take two distinct slices of a word`() {
        val problem = admitSmt(
            "(declare-const a (Array (_ BitVec 2) (_ BitVec 4))) " +
                "(assert (= (concat (select a #b00) (select a #b00)) #x12))",
        )

        val result = problem.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `a second use of an output keeps its defining relation in the solver`() {
        val problem = admitSmt(
            "(declare-const a (Array (_ BitVec 2) (_ BitVec 4))) " +
                "(assert (= (select a #b00) (bvadd (select a #b01) #x1))) " +
                "(assert (= (select a #b01) (select a #b00)))",
        )

        val result = problem.solveSource()

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `reading a chain of array outputs should share intermediate words within one model`() {
        val script = buildString {
            appendLine("(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))")
            appendLine("(assert (= (select a (_ bv0 8)) #x00))")
            for (i in 1..24) {
                appendLine("(assert (= (select a (_ bv$i 8)) (bvadd (select a (_ bv${i - 1} 8)) #x01)))")
            }
        }
        val problem = admitSmt(script)
        val assignment = problem.satisfyingAssignment()
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 6_000L }, WorkMeter { work += it })

        val model = problem.reconstructModel(assignment, control)

        val array = assertIs<SmtValue.Array>(model.values.single().second)
        assertEquals(SmtValue.BitVector("00011000"), array.entries.toMap()[SmtValue.BitVector("00011000")])
    }
}
