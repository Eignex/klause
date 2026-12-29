package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals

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

    @Test
    fun `a disequality against fresh slices should reconstruct a different word within a small budget`() {
        val output = "(concat (select a #x01) (select a #x00))"
        val equal = "(= (bvadd p p) $output)"
        for (relation in listOf("(= false $equal)", "(not $equal)", "(distinct $output (bvadd p p))")) {
            val script = """
                (declare-const x (_ BitVec 32))
                (declare-const a (Array (_ BitVec 8) (_ BitVec 16)))
                (assert (= x #x00010003))
                (assert (let ((p (bvmul x x))) $relation))
            """.trimIndent()
            var work = 0L
            val control = ExecutionControl(Cancellation { work >= 12_000L }, WorkMeter { work += it })

            val problem = admitSmt(script, cancellation = control)
            val model = problem.reconstructModel(problem.satisfyingAssignment())

            val array = assertIs<SmtValue.Array>(model.values.single { it.first.name == "a" }.second)
            val entries = array.entries.toMap()
            val high = assertIs<SmtValue.BitVector>(entries[SmtValue.BitVector("00000001")])
            val low = assertIs<SmtValue.BitVector>(entries[SmtValue.BitVector("00000000")])
            assertNotEquals("00000000000011000000000000010010", high.bits + low.bits, relation)
        }
    }

    @Test
    fun `negating a word disequality should restore the entire defined value`() {
        val problem = admitSmt(
            "(declare-const a (Array (_ BitVec 2) (_ BitVec 4))) " +
                "(assert (not (distinct (select a #b10) #x7)))",
        )

        val model = problem.reconstructModel(problem.satisfyingAssignment())

        val array = assertIs<SmtValue.Array>(model.values.single().second)
        assertEquals(SmtValue.BitVector("0111"), array.entries.single().second)
    }
}
