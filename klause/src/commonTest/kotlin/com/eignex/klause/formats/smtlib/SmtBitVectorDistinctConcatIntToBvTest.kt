package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.theory.smt.SmtTermCheckResult
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtBitVectorDistinctConcatIntToBvTest {
    @Test
    fun `pigeonhole bitvector distinct refutes snapshot export and incremental session immediately`() {
        val source = "(declare-const a (_ BitVec 1)) (declare-const b (_ BitVec 1)) " +
            "(declare-const c (_ BitVec 1)) (assert (distinct a b c))"

        val exported = admitSmt(source)

        assertIs<OpenTheoryResult.Unsat>(exported.solveSource())
        assertEquals(listOf("unsat"), nativeReplies("(set-logic QF_BV) $source (check-sat)"))
    }

    @Test
    fun `duplicate and root equated bitvector distinct refutes snapshot and incremental session`() {
        val duplicateSource = "(declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 8)) " +
            "(assert (distinct a b a))"
        val fixedDuplicateSource = "(declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 8)) " +
            "(declare-const c (_ BitVec 8)) (assert (= a #x2a)) (assert (= b #x2a)) (assert (distinct a b c))"

        assertIs<OpenTheoryResult.Unsat>(admitSmt(duplicateSource).solveSource())
        assertEquals(listOf("unsat"), nativeReplies("(set-logic QF_BV) $duplicateSource (check-sat)"))
        assertIs<OpenTheoryResult.Unsat>(admitSmt(fixedDuplicateSource).solveSource())
        assertEquals(listOf("unsat"), nativeReplies("(set-logic QF_BV) $fixedDuplicateSource (check-sat)"))
    }

    @Test
    fun `small word snapshot distinct retains AllDifferent and detects finite domain collisions`() {
        val satSource = buildString {
            for (i in 0 until 5) appendLine("(declare-const x$i (_ BitVec 4))")
            appendLine("(assert (distinct x0 x1 x2 x3 x4))")
            appendLine("(assert (bvult x0 #x5)) (assert (bvult x1 #x5)) (assert (bvult x2 #x5))")
            appendLine("(assert (bvult x3 #x5)) (assert (bvult x4 #x5))")
        }
        val unsatSource = buildString {
            for (i in 0 until 5) appendLine("(declare-const x$i (_ BitVec 4))")
            appendLine("(assert (distinct x0 x1 x2 x3 x4))")
            for (i in 0 until 5) appendLine("(assert (= ((_ extract 3 2) x$i) #b10))")
        }

        val satProblem = admitSmt(satSource)
        assertTrue(satProblem.model.factors.any { it is AllDifferent })
        val values = satProblem.reconstructModel(satProblem.satisfyingAssignment()).values.map { it.second }
        assertEquals(5, values.toSet().size)

        val unsatProblem = admitSmt(unsatSource)
        assertTrue(unsatProblem.model.factors.any { it is AllDifferent })
        assertIs<OpenTheoryResult.Unsat>(unsatProblem.solveSource())
    }

    @Test
    fun `reified small word distinct preserves both true and false branches`() {
        val declarations = (0 until 5).joinToString(" ") { "(declare-const x$it (_ BitVec 4))" } +
            " (declare-const p Bool)"
        val falseBranchSat = "$declarations (assert (= p (distinct x0 x1 x2 x3 x4))) (assert (not p))"
        val falseBranchUnsat = "$declarations (assert (= p (distinct x0 x1 x2 x3 x4))) (assert (not p)) " +
            "(assert (= x0 #x0)) (assert (= x1 #x1)) (assert (= x2 #x2)) (assert (= x3 #x3)) (assert (= x4 #x4))"
        val trueBranchUnsat = "$declarations (assert (= p (distinct x0 x1 x2 x3 x4))) (assert p) (assert (= x1 x3))"

        val satProblem = admitSmt(falseBranchSat)
        val model = satProblem.reconstructModel(satProblem.satisfyingAssignment()).values
            .associate { it.first.name to it.second }
        assertEquals(SmtValue.Boolean(false), model["p"])
        val wordValues = (0 until 5).map { model.getValue("x$it") }
        assertTrue(wordValues.toSet().size < 5)

        assertIs<OpenTheoryResult.Unsat>(admitSmt(falseBranchUnsat).solveSource())
        assertIs<OpenTheoryResult.Unsat>(admitSmt(trueBranchUnsat).solveSource())
    }

    @Test
    fun `large arity wide bitvector distinct preserves soundness on true and false branches`() {
        val count = 34
        val decls = (0 until count).joinToString(" ") { "(declare-const x$it (_ BitVec 16))" }
        val names = (0 until count).joinToString(" ") { "x$it" }
        val fixedDistinct = (0 until count).joinToString(" ") { "(assert (= x$it (_ bv${it * 3} 16)))" }
        val fixedDup = (0 until count).joinToString(" ") {
            val v = if (it == count - 1) 6 else it * 3
            "(assert (= x$it (_ bv$v 16)))"
        }

        val rootSat = admitSmt("$decls $fixedDistinct (assert (distinct $names))")
        assertIs<OpenTheoryResult.Sat>(rootSat.solveSource())

        val rootUnsat = admitSmt("$decls $fixedDup (assert (distinct $names))")
        assertIs<OpenTheoryResult.Unsat>(rootUnsat.solveSource())

        val reifiedFalseSat = admitSmt(
            "$decls (declare-const p Bool) $fixedDup (assert (= p (distinct $names))) (assert (not p))",
        )
        val reifiedModel = reifiedFalseSat.reconstructModel(reifiedFalseSat.satisfyingAssignment()).values
            .associate { it.first.name to it.second }
        assertEquals(SmtValue.Boolean(false), reifiedModel["p"])

        val reifiedFalseUnsat = admitSmt(
            "$decls (declare-const p Bool) $fixedDistinct (assert (= p (distinct $names))) (assert (not p))",
        )
        assertIs<OpenTheoryResult.Unsat>(reifiedFalseUnsat.solveSource())
    }

    @Test
    fun `large arity distinct in incremental session preserves true and false branches`() {
        val count = 34
        val decls = (0 until count).joinToString(" ") { "(declare-const x$it (_ BitVec 16))" }
        val names = (0 until count).joinToString(" ") { "x$it" }
        val fixedDistinct = (0 until count).joinToString(" ") { "(assert (= x$it (_ bv$it 16)))" }

        assertEquals(
            listOf("sat"),
            nativeReplies("(set-logic QF_BV) $decls $fixedDistinct (assert (distinct $names)) (check-sat)"),
        )
        assertEquals(
            listOf("unsat"),
            nativeReplies(
                "(set-logic QF_BV) $decls (declare-const p Bool) $fixedDistinct " +
                    "(assert (= p (distinct $names))) (assert (not p)) (check-sat)",
            ),
        )
    }

    @Test
    fun `deep nested bitvector concatenations stay linear in snapshot and incremental lowering`() {
        val repeats = 80
        var chain = "x"
        repeat(repeats - 1) { chain = "(concat $chain x)" }
        val zeros = "#x" + "00".repeat(repeats)
        val source = "(declare-const x (_ BitVec 8)) (assert (= $chain $zeros))"

        var exportWork = 0L
        val exportControl = ExecutionControl(Cancellation { exportWork >= 40_000L }, WorkMeter { exportWork += it })
        val exported = admitSmt(source, cancellation = exportControl)
        assertTrue(exportWork < 40_000L)
        assertEquals(
            SmtValue.BitVector("00000000"),
            exported.reconstructModel(exported.satisfyingAssignment()).values.single().second,
        )

        assertEquals(listOf("sat"), nativeReplies("(set-logic QF_BV) $source (check-sat)"))
    }

    @Test
    fun `let bound concatenation prefixes preserve bit order and separately referenced slices`() {
        val source = buildString {
            appendLine("(declare-const a (_ BitVec 4))")
            appendLine("(declare-const b (_ BitVec 4))")
            appendLine("(declare-const c (_ BitVec 4))")
            appendLine("(declare-const d (_ BitVec 4))")
            appendLine("(assert (let ((p1 (concat a b)))")
            appendLine("  (let ((p2 (concat p1 c)))")
            appendLine("    (let ((p3 (concat p2 d)))")
            appendLine("      (and (= p1 #xa5) (= p2 #xa53) (= p3 #xa53c) (= ((_ extract 11 4) p3) #x53))))))")
        }

        val exported = admitSmt(source)
        val model = exported.reconstructModel(exported.satisfyingAssignment()).values
            .associate { it.first.name to it.second }
        assertEquals(SmtValue.BitVector("1010"), model["a"])
        assertEquals(SmtValue.BitVector("0101"), model["b"])
        assertEquals(SmtValue.BitVector("0011"), model["c"])
        assertEquals(SmtValue.BitVector("1100"), model["d"])

        assertEquals(listOf("sat"), nativeReplies("(set-logic QF_BV) $source (check-sat)"))
    }

    @Test
    fun `concatenation polls cancellation across deep chains`() {
        SmtTermSession().use { s ->
            var polls = 0
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = { if (++polls >= 16) throw CancellationException("cancelled") },
                bail = { error("unexpected bail") },
            )
            val x = s.declareConst("x", SmtTermSort.BitVector(8))
            assertFailsWith<CancellationException> {
                bv.concat(List(64) { x })
            }
        }
    }

    @Test
    fun `repeated int_to_bv conversions reuse bits quotient and channels in snapshot export`() {
        val decl = "(declare-const x Int) "
        val once = "$decl (assert (= ((_ int_to_bv 8) x) #x01))"
        val repeated = "$decl (assert (= ((_ int_to_bv 8) x) #x01)) " +
            "(assert (bvult ((_ int_to_bv 8) x) #x80)) " +
            "(assert (= ((_ int_to_bv 8) (+ x 0)) #x01))"

        val onceExport = admitSmt(once)
        val repeatedExport = admitSmt(repeated)
        assertEquals(onceExport.model.numIntVars, repeatedExport.model.numIntVars)
        val exportModel = repeatedExport.reconstructModel(repeatedExport.satisfyingAssignment()).values
            .associate { it.first.name to it.second }
        assertEquals(1L, assertIs<SmtValue.Integer>(exportModel["x"]).value.toLong().mod(256L))
    }

    @Test
    fun `repeated affine int_to_bv conversions fold constants and reuse equivalent expressions`() {
        val decl = "(declare-const x Int) "
        val once = "$decl (assert (= ((_ int_to_bv 8) (+ x 1)) #x05))"
        val repeated = "$decl (assert (= ((_ int_to_bv 8) (+ x 1)) #x05)) " +
            "(assert (= ((_ int_to_bv 8) (+ 1 x)) #x05)) " +
            "(assert (= ((_ int_to_bv 8) (- 7)) #xf9)) " +
            "(assert (= ((_ int_to_bv 8) 261) #x05))"

        val onceExport = admitSmt(once)
        val repeatedExport = admitSmt(repeated)
        assertEquals(onceExport.model.numIntVars, repeatedExport.model.numIntVars)
        assertIs<OpenTheoryResult.Sat>(repeatedExport.solveSource())
    }

    @Test
    fun `incremental int_to_bv respects push pop scoped declarations and resets`() {
        val replies = nativeReplies(
            """
            (set-logic QF_BV)
            (declare-const x Int)
            (assert (= ((_ int_to_bv 8) x) #x01))
            (assert (bvult ((_ int_to_bv 8) x) #x80))
            (check-sat)
            (push 1)
            (declare-const y Int)
            (assert (= ((_ int_to_bv 8) y) #x02))
            (assert (= ((_ int_to_bv 8) y) #x03))
            (check-sat)
            (pop 1)
            (push 1)
            (declare-const y Int)
            (assert (= ((_ int_to_bv 8) y) #x02))
            (check-sat)
            (pop 1)
            (reset)
            (declare-const x Int)
            (assert (= ((_ int_to_bv 8) x) #x04))
            (check-sat)
            """.trimIndent(),
        )
        assertEquals(listOf("sat", "unsat", "sat", "sat"), replies)

        SmtTermSession().use { s ->
            val bv = SmtIncrementalBitVectors(termSession = s, poll = {}, bail = { error("unexpected bail") })
            val x = s.declareConst("x", SmtTermSort.Int)
            val first = bv.applyIndexedOperator("int_to_bv", listOf("8"), listOf(x))
            val second = bv.applyIndexedOperator("int_to_bv", listOf("8"), listOf(x))
            assertEquals(first.id, second.id)
            s.assertFormula(s.eq(first, bv.parseHexLiteral("#x01")))
            assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
        }
    }

    @Test
    fun `constant int_to_bv polls cancellation before allocating wide storage`() {
        SmtTermSession().use { s ->
            var polls = 0
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = { if (++polls >= 16) throw CancellationException("cancelled") },
                bail = { error("unexpected bail") },
            )
            assertFailsWith<CancellationException> {
                bv.applyIndexedOperator("int_to_bv", listOf(Int.MAX_VALUE.toString()), listOf(s.intConst(0L)))
            }
        }
    }

    @Test
    fun `guarded ite branches with int_to_bv preserve activation semantics`() {
        val source = "(declare-const p Bool) (declare-const x Int) (declare-const y Int) " +
            "(assert (= (ite p ((_ int_to_bv 4) x) ((_ int_to_bv 4) y)) #x7)) " +
            "(assert (= ((_ int_to_bv 4) x) #x9)) (assert (not p))"

        val exported = admitSmt(source)
        val model = exported.reconstructModel(exported.satisfyingAssignment()).values
            .associate { it.first.name to it.second }
        assertEquals(SmtValue.Boolean(false), model["p"])
        assertEquals(9L, assertIs<SmtValue.Integer>(model["x"]).value.toLong().mod(16L))
        assertEquals(7L, assertIs<SmtValue.Integer>(model["y"]).value.toLong().mod(16L))
    }
}
