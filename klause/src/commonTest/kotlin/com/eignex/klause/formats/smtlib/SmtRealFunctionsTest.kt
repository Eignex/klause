package com.eignex.klause.formats.smtlib

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

// Scripts whose real functions stand beside words, functions, arrays, datatypes or free sorts.
class SmtRealFunctionsTest {
    @Test
    fun `an unselected array read should not evaluate the logarithm in its index`() {
        assertSolves<OpenTheoryResult.Sat>("$ARRAY_READ (assert (not p))")
    }

    @Test
    fun `a selected array read should evaluate the logarithm in its index`() {
        assertSolves<OpenTheoryResult.Unsat>("$ARRAY_READ (assert p)")
    }

    @Test
    fun `an unselected array store should not evaluate the logarithm of its element`() {
        assertSolves<OpenTheoryResult.Sat>("$ARRAY_STORE (assert (not p))")
    }

    @Test
    fun `a selected array store should evaluate the logarithm of its element`() {
        assertSolves<OpenTheoryResult.Unsat>("$ARRAY_STORE (assert p)")
    }

    @Test
    fun `a function argument should evaluate its logarithm`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "(declare-fun f (Real) Int) (declare-const x Real) (assert (= (f (log x)) 0)) (assert (= x (- 1.0)))",
        )
    }

    @Test
    fun `an unselected datatype field should not evaluate its logarithm`() {
        assertSolves<OpenTheoryResult.Sat>("$BOX_FIELD (assert (not p))")
    }

    @Test
    fun `a selected datatype field should evaluate its logarithm`() {
        assertSolves<OpenTheoryResult.Unsat>("$BOX_FIELD (assert p)")
    }

    @Test
    fun `a match case that is not taken should not evaluate its logarithm`() {
        assertSolves<OpenTheoryResult.Sat>("$MATCH (assert (= b empty))")
    }

    @Test
    fun `a match case that is taken should evaluate its logarithm`() {
        assertSolves<OpenTheoryResult.Unsat>("$MATCH (assert ((_ is full) b))")
    }

    @Test
    fun `an asserted conditional should evaluate only its selected branch`() {
        assertSolves<OpenTheoryResult.Sat>(
            "$FREE_SORT (assert (or p q)) (assert (ite p q (> (log (- 1.0)) 0.0)))",
        )
    }

    @Test
    fun `a definition should not evaluate its logarithm where no call is selected`() {
        assertSolves<OpenTheoryResult.Sat>("$TWO_CALLS (assert (not p)) (assert (not q))")
    }

    @Test
    fun `a definition should evaluate its logarithm where a later call is selected`() {
        assertSolves<OpenTheoryResult.Unsat>("$TWO_CALLS (assert (not p)) (assert q)")
    }

    @Test
    fun `a definition should evaluate the logarithm of each argument where that call is selected`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$FREE_SORT (define-fun g ((x Real)) Real (log x)) (assert (= (ite p (g (- 1.0)) 0.0) 0.0)) " +
                "(assert (= (ite q (g (- 1.0)) 0.0) 0.0)) (assert (not p)) (assert q)",
        )
    }

    @Test
    fun `a selected logarithm should have its value`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$FREE_SORT (declare-const x Real) (assert (= (ite p (log x) 5.0) 5.0)) (assert (= x 1.0)) " +
                "(assert (or p q)) (assert (=> q p))",
        )
    }

    @Test
    fun `pi should have its value`() {
        assertSolves<OpenTheoryResult.Unsat>("$FREE_SORT (assert (< pi 3.0))")
    }

    @Test
    fun `a constant array should hold the value of a function`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "(declare-const i Int) (assert (< (select ((as const (Array Int Real)) (exp 1.0)) i) 0.0))",
        )
    }

    @Test
    fun `an irrational function result should be read back beside a word`() {
        val parsed = admitSmt(
            "(declare-const w (_ BitVec 2)) (declare-const x Real) (declare-const y Real) (assert (= w #b01)) " +
                "(assert (= x 1.0)) (assert (= y (exp x)))",
        )

        val values = parsed.modelValues()

        assertEquals(SmtValue.BitVector("01"), values.getValue("w"))
        assertTrue("exp" in assertIs<SmtValue.Real>(values.getValue("y")).term)
    }

    @Test
    fun `an array should have different elements at a rational and an irrational index`() {
        val parsed = admitSmt(
            "(declare-const a (Array Real Int)) (assert (= (select a (exp 1.0)) 1)) (assert (= (select a 2.0) 2))",
        )

        val array = assertIs<SmtValue.Array>(parsed.modelValues().getValue("a"))
        val elements = array.entries.map { it.second } + array.default
        assertTrue(elements.containsAll(listOf(SmtValue.Integer("1"), SmtValue.Integer("2"))))
    }

    @Test
    fun `a maximum beside a function should be answered as the source states it`() {
        val source = admitSmt(
            "$FREE_SORT (declare-const x Real) (declare-const y Real) (assert (= x 1.0)) (assert (= y (exp x))) " +
                "(maximize (- 3.0 x)) (check-sat)",
        ).source
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, maximize = true)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertEquals(
            SourceValue.Rational(BigFraction.ofLong(2)), assertIs<SourceAnswer.Optimal>(result.answer).value,
        )
    }

    private fun SmtLibProblem.modelValues(): Map<String, SmtValue> {
        val assignment = assertIs<OpenTheoryResult.Sat>(solveThroughSetup()).assignment
        return reconstructModel(assignment).values.associate { it.first.name to it.second }
    }

    private companion object {
        // The conditions are open while the terms are read, so that only the solver selects a branch.
        const val ARRAY_READ = "(declare-const a (Array Real Int)) (declare-const p Bool) " +
            "(assert (= (ite p (select a (log (- 1.0))) 1) 1))"
        const val ARRAY_STORE = "(declare-const a (Array Int Real)) (declare-const p Bool) " +
            "(assert (= (ite p (select (store a 0 (log (- 1.0))) 0) 0.0) 0.0))"
        const val BOX_FIELD = "(declare-datatype Box ((box (field Real)))) (declare-const p Bool) " +
            "(assert (= (field (ite p (box (log (- 1.0))) (box 1.0))) 1.0))"
        const val MATCH = "(declare-datatype Box ((empty) (full (field Real)))) (declare-const b Box) " +
            "(assert (= (match b ((empty 0.0) ((full v) (+ v (log (- 1.0)))))) 0.0))"
        const val FREE_SORT = "(declare-sort S 0) (declare-const p Bool) (declare-const q Bool)"
        const val TWO_CALLS = "$FREE_SORT (define-fun bad () Real (log (- 1.0))) " +
            "(assert (= (ite p bad 0.0) 0.0)) (assert (= (ite q bad 0.0) 0.0))"
    }
}
