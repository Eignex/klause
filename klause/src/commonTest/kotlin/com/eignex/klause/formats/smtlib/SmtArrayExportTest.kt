package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

// Scripts with arrays whose problem comes from the clauses and rows of an incremental session.
class SmtArrayExportTest {
    @Test
    fun `repeated modulo over nested array reads should recover a validated witness within a small budget`() {
        val offsets = listOf(16, 36, 24, 20, 0, 32, 8, 4, 28, 12)
        fun sumOfReads(name: String): String = offsets.joinToString(" ", prefix = "(+ ", postfix = ")") { offset ->
            if (offset == 0) "(select $name |main_~#x~0.offset|)"
            else "(select $name (+ |main_~#x~0.offset| $offset))"
        }
        fun modExpr(name: String): String =
            "(mod (let (($name (select |#memory_int| |main_~#x~0.base|))) ${sumOfReads(name)}) 4294967296)"
        val script = """
            (set-logic QF_ANIA)
            (declare-fun |#memory_int| () (Array Int (Array Int Int)))
            (declare-fun |main_~#x~0.base| () Int)
            (declare-fun |main_~#x~0.offset| () Int)
            (declare-fun main_~ret~1 () Int)
            (assert (not (let ((_cse0 ${modExpr("_cse1")}))
                (and (= main_~ret~1 _cse0) (<= _cse0 2147483647) (= |main_~#x~0.offset| 0)))))
            (assert (< 2147483647 ${modExpr("_cse0")}))
            (assert (= |main_~#x~0.offset| 0))
            (assert (= (+ main_~ret~1 4294967296) ${modExpr("_cse0")}))
        """.trimIndent()
        val parsed = export(script)
        val result = assertIs<OpenTheoryResult.Sat>(
            BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 1L, maxDecisions = 500L)),
        )
        val checked = parsed.source.witnessValidators.single().validate(result.assignment, ExecutionControl.Never)
        assertIs<SourceEvidenceCheck.Checked>(checked)
        val values = parsed.reconstructModel(result.assignment).values.associate { it.first.name to it.second }
        assertEquals(SmtValue.Integer("0"), values.getValue("|main_~#x~0.offset|"))
    }

    @Test
    fun `modulo over merged array reads should propagate into outer array congruence`() {
        assertUnsat(
            "$INTEGERS (assert (= i j)) " +
                "(assert (distinct (select b (mod (select a i) 16)) (select b (mod (select a j) 16))))",
        )
    }

    @Test
    fun `quotient over shifted equal array reads should reflect the divisor multiple`() {
        assertUnsat(
            "$INTEGERS (assert (= i j)) " +
                "(assert (distinct (div (+ (select a i) 32) 16) (+ (div (select a j) 16) 2)))",
        )
    }

    @Test
    fun `negative divisor modulo should agree for equal array reads`() {
        assertUnsat(
            "$INTEGERS (assert (= i j)) " +
                "(assert (distinct (mod (select a i) (- 16)) (mod (select a j) (- 16))))",
        )
    }

    @Test
    fun `negative divisor quotient should shift oppositely for equal array reads`() {
        assertUnsat(
            "$INTEGERS (assert (= i j)) " +
                "(assert (distinct (div (+ (select a i) 32) (- 16)) (- (div (select a j) (- 16)) 2)))",
        )
    }

    @Test
    fun `modulo over a wide constant divisor should equate equal array sums`() {
        val divisor = "1208925819614629174706176"
        val half = "604462909807314587353087"
        val script = """
            (declare-const a (Array Int Int))
            (declare-const r Int)
            (assert (> (mod (+ (select a 0) (select a 4)) $divisor) $half))
            (assert (= (+ r $divisor) (mod (+ (select a 0) (select a 4)) $divisor)))
            (assert (not (and (= r (mod (+ (select a 0) (select a 4)) $divisor))
                (<= (mod (+ (select a 0) (select a 4)) $divisor) $half))))
        """.trimIndent()
        val parsed = export(script)
        val result = assertIs<OpenTheoryResult.Sat>(
            BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 1L, maxDecisions = 500L)),
        )
        val checked = parsed.source.witnessValidators.single().validate(result.assignment, ExecutionControl.Never)
        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `division over a dividend fixed by root equalities should settle quotient and remainder`() {
        assertUnsat(
            "$INTEGERS (assert (= (select a i) 42)) (assert (= i j)) " +
                "(assert (or (distinct (div (select a j) 16) 2) (distinct (mod (select a j) 16) 10)))",
        )
    }

    @Test
    fun `nested modulo over equal array reads should select the outer remainder and stay congruent`() {
        assertUnsat(
            "$INTEGERS (assert (= i j)) " +
                "(assert (distinct (mod (+ (mod (select a i) 16) (mod (select b i) 16)) 16) " +
                "(mod (+ (mod (select a j) 16) (mod (select b j) 16)) 16)))",
        )
    }

    @Test
    fun `wide bounded integer equality rows without divisions should export linearly`() {
        fun exportWork(termCount: Int): Long {
            val script = buildString {
                appendLine("(declare-const a (Array Int Int))")
                for (i in 0 until termCount) {
                    appendLine("(declare-const x$i Int)")
                    appendLine("(assert (<= 0 x$i)) (assert (<= x$i 1))")
                }
                append("(assert (= (+ ")
                for (i in 0 until termCount) append("x$i ")
                appendLine(") ${termCount / 2}))")
                appendLine("(assert (= (select a 0) x0))")
            }
            var work = 0L
            val control = ExecutionControl(accounting = WorkMeter { work += it })
            assertNotNull(
                exportSmtBitVectors(
                    captureSmtSource(SExprReader(script).readAll(), control),
                    ProblemSettings(),
                    control,
                    smtLibSemantics.resolve(),
                ),
            )
            return work
        }

        val smallWork = exportWork(32)
        val largeWork = exportWork(128)

        assertTrue(largeWork < smallWork * 8, "expected linear export work, got $smallWork -> $largeWork")
    }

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

    @Test
    fun `snapshot equality over disjoint constant store chain should export linearly`() {
        fun exportWork(storeCount: Int): Long {
            val script = buildString {
                appendLine("(declare-const a (Array Int Int))")
                var current = "a"
                repeat(storeCount) { i -> current = "(store $current $i ${i + 100})" }
                appendLine("(assert (= $current a))")
            }
            var work = 0L
            val control = ExecutionControl(accounting = WorkMeter { work += it })
            assertNotNull(
                exportSmtBitVectors(
                    captureSmtSource(SExprReader(script).readAll(), control),
                    ProblemSettings(),
                    control,
                    smtLibSemantics.resolve(),
                ),
            )
            return work
        }

        val smallWork = exportWork(16)
        val largeWork = exportWork(64)

        assertTrue(largeWork < smallWork * 8, "expected linear export work, got $smallWork -> $largeWork")
    }

    @Test
    fun `snapshot equality over disjoint constant store chain should reconstruct stored values`() {
        val parsed = export(
            "(declare-const a (Array Int Int)) " +
                "(assert (= (store (store (store a 0 7) 1 8) 2 9) a))",
        )

        val a = assertIs<SmtValue.Array>(parsed.modelValues().getValue("a"))

        assertEquals(SmtValue.Integer("7"), a.entries.last { it.first == SmtValue.Integer("0") }.second)
        assertEquals(SmtValue.Integer("8"), a.entries.last { it.first == SmtValue.Integer("1") }.second)
        assertEquals(SmtValue.Integer("9"), a.entries.last { it.first == SmtValue.Integer("2") }.second)
    }

    @Test
    fun `snapshot equality over disjoint constant store chain should reject conflicting base read`() {
        assertUnsat(
            "(declare-const a (Array Int Int)) " +
                "(assert (= (store (store (store a 0 7) 1 8) 2 9) a)) " +
                "(assert (= (select a 0) 99))",
        )
    }

    @Test
    fun `overwritten constant keys in store chain should satisfy reads matching each version`() {
        val parsed = export(
            """
            (declare-const a (Array Int Int))
            (assert (let ((s1 (store (store a 0 7) 1 8)))
                (let ((s2 (store (store s1 0 9) 2 10)))
                    (and (= (select s1 0) 7) (= (select s2 0) 9) (= (select s2 1) 8)))))
            """.trimIndent(),
        )

        assertIs<OpenTheoryResult.Sat>(parsed.solveSource())
    }

    @Test
    fun `overwritten constant keys in store chain should reject reads conflicting with an earlier version`() {
        assertUnsat(
            """
            (declare-const a (Array Int Int))
            (assert (let ((s1 (store (store a 0 7) 1 8)))
                (let ((s2 (store (store s1 0 9) 2 10)))
                    (distinct (select s1 0) 7))))
            """.trimIndent(),
        )
    }

    @Test
    fun `possible alias above disjoint store chain should take the latest write when indexes match`() {
        assertUnsat(
            "(declare-const a (Array Int Int)) (declare-const k Int) " +
                "(assert (= k 0)) " +
                "(assert (distinct (select (store (store (store a 0 7) 1 8) k 9) 0) 9))",
        )
    }

    @Test
    fun `possible alias above disjoint store chain should fall through to earlier writes when indexes differ`() {
        assertUnsat(
            "(declare-const a (Array Int Int)) (declare-const k Int) " +
                "(assert (distinct k 0)) " +
                "(assert (distinct (select (store (store (store a 0 7) 1 8) k 9) 0) 7))",
        )
    }

    @Test
    fun `extensional equality over disjoint store chain should propagate base reads to peers`() {
        assertUnsat(
            "(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) " +
                "(assert (= (store (store (store a 0 7) 1 8) 2 9) b)) " +
                "(assert (= (select a 5) 10)) (assert (= (select b 5) 20))",
        )
    }

    @Test
    fun `extensional equality over disjoint store chain should compare store writes across peers`() {
        assertUnsat(
            "(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) " +
                "(assert (= (store (store a 0 7) 1 8) (store (store b 0 7) 1 9)))",
        )
    }

    @Test
    fun `bitvector store chain witness validation should stay subquadratic across chain lengths`() {
        fun validationWork(storeCount: Int): Long {
            val script = buildString {
                appendLine("(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))")
                var current = "a"
                repeat(storeCount) { i ->
                    val addr = i.toString(16).padStart(2, '0')
                    current = "(store $current #x$addr #x00)"
                }
                appendLine("(assert (= $current a))")
            }
            val parsed = export(script)
            val assignment = parsed.satisfyingAssignment()
            var work = 0L
            val checked = parsed.source.witnessValidators.single().validate(
                assignment,
                ExecutionControl(accounting = WorkMeter { work += it }),
            )
            assertIs<SourceEvidenceCheck.Checked>(checked)
            return work
        }

        val smallWork = validationWork(16)
        val largeWork = validationWork(64)

        assertTrue(largeWork < smallWork * 12, "expected subquadratic growth, got $smallWork -> $largeWork")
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
