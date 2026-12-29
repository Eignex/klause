package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

// Scripts with functions and free sorts whose problem comes from the clauses and rows of an incremental session.
class SmtCongruenceExportTest {
    @Test
    fun `arguments that turn out equal should have one result`() {
        val cases = listOf(
            "(declare-const a Int) (declare-const b Int) (declare-fun f (Int) Int) (assert (and (<= a b) (<= b a)))",
            "(declare-const a Real) (declare-const b Real) (declare-fun f (Real) Bool) " +
                "(assert (and (<= a b) (<= b a)))",
            "(declare-const a (_ BitVec 3)) (declare-const b (_ BitVec 3)) " +
                "(declare-fun f ((_ BitVec 3)) (_ BitVec 2)) (assert (and (bvule a b) (bvule b a)))",
            "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-const c U) (declare-const p Bool) " +
                "(declare-fun f (U) U) (assert (ite p (= a b) (= a c))) (assert (=> (not p) (= b c)))",
        )

        for (script in cases) {
            val parsed = export("$script (assert (distinct (f a) (f b)))")

            assertIs<OpenTheoryResult.Unsat>(parsed.solveSource(), script)
        }
    }

    @Test
    fun `arguments that are equal from the start should have one result`() {
        val parsed = export(
            "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-fun f (U) U) " +
                "(declare-fun g (U U) Int) (assert (= a b)) (assert (distinct (g (f a) b) (g (f b) a)))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a function of a Boolean should take at most two values`() {
        val parsed = export(
            "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool) (declare-fun f (Bool) Int) " +
                "(assert (< (f p) (f q) (f r)))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a free sort should have a value for each of its terms`() {
        val parsed = export(
            "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-fun f (U) U) " +
                "(assert (distinct a b (f a) (f b) (f (f a))))",
        )

        val values = parsed.modelValues()

        val function = assertIs<SmtValue.Function>(values.getValue("f"))
        assertEquals(5, (function.entries.map { it.second } + values.getValue("a") + values.getValue("b")).toSet().size)
    }

    @Test
    fun `arguments that differ from the start should need no statement`() {
        val script = "(declare-const a Int) (declare-const b Int) (declare-const v (_ BitVec 3)) " +
            "(declare-const w (_ BitVec 3)) (declare-fun f (Int) Int) (declare-fun g ((_ BitVec 3)) Int) " +
            "(assert (< (+ (f a) (f b) (g v) (g w)) 9)) "
        val related = export("$script (assert (<= a b)) (assert (bvule v w))").model.factors.size

        val cases = listOf("(<= a b)" to "(< a b)", "(<= a b)" to "(not (= a b))", "(bvule v w)" to "(bvult v w)",
            "(bvule v w)" to "(not (= v w))")
        for ((weak, strict) in cases) {
            val apart = export("$script (assert (<= a b)) (assert (bvule v w))".replace(weak, strict))

            assertTrue(apart.model.factors.size < related, strict)
        }
    }

    @Test
    fun `applications over listed elements should read a shared table`() {
        val script = buildString {
            append("(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-fun f (U) U) ")
            append("(assert (distinct a b)) (assert (= (f a) a)) (assert (= (f b) b)) ")
            for (i in 0 until 10) {
                append("(declare-const x$i U) (declare-const y$i U) ")
                append("(assert (or (= x$i a) (= b x$i))) (assert (= (f x$i) y$i)) ")
            }
        }
        val pairwise = export(script.replace("(= b x0)", "(= b x0) (= x0 y0)"))

        val table = export(script)

        assertTrue(table.model.factors.size < pairwise.model.factors.size)
        assertIs<OpenTheoryResult.Unsat>(export("$script (assert (distinct x3 y3))").solveSource())
    }

    @Test
    fun `functions and free constants should be read back from a witness`() {
        val parsed = export(
            "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-const w (_ BitVec 2)) " +
                "(declare-fun f ((_ BitVec 2) Bool) U) (assert (distinct a b)) (assert (= w #b10)) " +
                "(assert (= (f w true) a)) (assert (= (f w false) b))",
        )

        val values = parsed.modelValues()

        val word = SmtValue.BitVector("10")
        assertEquals(
            mapOf(
                listOf(word, SmtValue.Boolean(true)) to values.getValue("a"),
                listOf(word, SmtValue.Boolean(false)) to values.getValue("b"),
            ),
            assertIs<SmtValue.Function>(values.getValue("f")).entries.toMap(),
        )
    }

    @Test
    fun `a witness that breaks an assertion over a function should be rejected`() {
        val parsed = export("(declare-const n Int) (declare-fun f (Int) Int) (assert (= n 3)) (assert (= (f n) 5))")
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
    fun `divisions of equal operands should have equal results`() {
        val script = "(declare-const a Int) (declare-const b Int) (declare-const k Int) (declare-const m Int) " +
            "(declare-fun f (Int) Int) (assert (> k (f 0) 0)) "
        val operands = listOf("(assert (= a b)) (assert (= k m))", "(assert (and (<= a b) (<= b a) (<= k m) (<= m k)))")

        for (equalities in operands) {
            for (operation in listOf("div", "mod")) {
                val parsed = export("$script $equalities (assert (distinct ($operation a k) ($operation b m)))")
                var polls = 0
                val params = BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { ++polls > 50_000 })

                val result = BacktrackSolver.source(parsed.model).solve(params)

                assertIs<OpenTheoryResult.Unsat>(result, "$equalities $operation")
            }
        }
    }

    @Test
    fun `divisions by zero should agree on equal dividends`() {
        val script = "(declare-const m Int) (declare-const n Int) (assert (distinct (div m 0) (div n 0)))"

        val apart = export("$script (declare-sort U 0) (assert (= m 4)) (assert (= n 5))")
        val equal = export("$script (declare-sort U 0) (assert (and (<= m n) (<= n m)))")

        assertIs<OpenTheoryResult.Sat>(apart.solveSource())
        assertIs<OpenTheoryResult.Unsat>(equal.solveSource())
    }

    @Test
    fun `irrational arguments that are equal should have one result`() {
        val parsed = export("$ROOTS (assert (distinct (f (* 2.0 x)) (f y)))")

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a function should be read back at irrational arguments`() {
        val parsed = export("$ROOTS (assert (= (f (* 2.0 x)) 1.0)) (assert (= (f y) 1.0)) (assert (= (f x) y))")

        val values = parsed.modelValues()

        val results = assertIs<SmtValue.Function>(values.getValue("f")).entries.map { it.second.toSmtLib() }
        assertEquals(2, results.size)
        assertEquals(1, results.count { it == "1.0" })
        assertEquals(1, results.count { it.startsWith("(root-obj") })
    }

    @Test
    fun `a real division by a product that is zero should be a division by zero`() {
        val parsed = export(
            "(declare-sort S 0) (declare-const x Real) (declare-const y Real) (assert (= (* y y) 0.0)) " +
                "(assert (distinct (/ x (* y y)) (/ x 0.0)))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `an instance of a sort with arguments should be one sort however it is written`() {
        val parsed = export(
            "(declare-sort F 2) (define-sort G (T) (F T Bool)) (declare-const a (G Int)) (declare-const p Bool) " +
                "(declare-const b (F Int Bool)) (declare-fun f ((F Int Bool)) Int) (assert (or p (= a b))) " +
                "(assert (or (not p) (= a b))) (assert (distinct (f a) (f b)))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `values of a sort with arguments should be read back with their instance`() {
        val parsed = export(
            "(declare-sort U 0) (declare-sort F 1) (declare-const a (F (F U))) (declare-const b (F (F U))) " +
                "(declare-fun f ((F (F U))) (F U)) (assert (distinct a b)) (assert (distinct (f a) (f b)))",
        )

        val values = parsed.modelValues()

        assertEquals("(F (F U))", assertIs<SmtValue.Uninterpreted>(values.getValue("a")).sort.toSmtLib())
        assertTrue(values.getValue("a") != values.getValue("b"))
        val function = assertIs<SmtValue.Function>(values.getValue("f"))
        assertEquals(2, function.entries.map { it.second }.toSet().size)
    }

    @Test
    fun `a sort constructor named like the marker of an indexed sort should keep its arguments`() {
        val parsed = export(
            "(declare-sort |_| 1) (declare-const a (|_| Int)) (declare-const b (|_| Int)) (assert (distinct a b))",
        )

        val values = parsed.modelValues()

        assertTrue(values.getValue("a") != values.getValue("b"))
    }

    private fun SmtLibProblem.modelValues(): Map<String, SmtValue> =
        reconstructModel(satisfyingAssignment()).values.associate { it.first.name to it.second }

    // Fails when the script would be reduced over its source terms instead.
    private fun export(script: String): SmtLibProblem = assertNotNull(
        exportSmtBitVectors(
            captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never),
            ProblemSettings(),
            ExecutionControl.Never,
            smtLibSemantics.resolve(),
        ),
        script,
    )

    private companion object {
        // Here y is twice x, which only their squares tell.
        const val ROOTS = "(declare-const x Real) (declare-const y Real) (declare-fun f (Real) Real) " +
            "(assert (= (* x x) 2.0)) (assert (> x 0.0)) (assert (= (* y y) 8.0)) (assert (> y 0.0))"
    }
}
