package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtProbeLimits
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SmtLibIncrementalSessionObjectiveTest {
    @Test
    fun `incremental session should reach the optimum of every theory that shapes the objective`() {
        val integer = "(declare-const x Int) (assert (>= (* 2 x) 5))"
        val real = "(declare-const x Real) (declare-const p Bool) (assert (ite p (<= (* 2 x) 5) (<= x 1.0)))"
        val function = """
            (declare-fun f (Int) Int) (declare-const x Int) (assert (<= 1 x 3))
            (assert (>= (f 1) 5)) (assert (>= (f 2) 4)) (assert (>= (f 3) 7))
        """
        val array = "(declare-const a (Array Int Int)) (declare-const i Int) (assert (<= 0 i 1))"
        val stored = "(select (store (store a 0 5) 1 3) i)"
        val word = "(declare-const w (_ BitVec 8)) (assert (bvugt w #x0a)) (assert (= ((_ extract 0 0) w) #b0))"
        val product = "(declare-const x Int) (declare-const y Int) (assert (<= (- 2) x 3)) (assert (<= (- 2) y 3))"
        val cases = listOf(
            Triple(integer, "(minimize x)", "(x 3)"),
            Triple(real, "(maximize x)", "(x (/ 5.0 2.0))"),
            Triple(function, "(minimize (f x))", "((f x) 4)"),
            Triple(array, "(minimize $stored)", "($stored 3)"),
            Triple(word, "(minimize (ubv_to_int w))", "((ubv_to_int w) 12)"),
            Triple(product, "(minimize (* x y))", "((* x y) (- 6))"),
        )

        for ((model, objective, optimum) in cases) {
            val replies = nativeReplies("$model $objective (check-sat) (get-objectives)")

            assertEquals(
                listOf("sat", "(objectives $optimum)"), replies.filterNot { it.startsWith(";") }, objective,
            )
            assertTrue("; optimizationStatus=optimal" in replies, "$objective: $replies")
        }
    }

    @Test
    fun `incremental session should answer an unbounded objective with the infinity it reaches`() {
        for ((objective, infinity) in listOf("(minimize (- 1 x))" to "(- oo)", "(maximize x)" to "oo")) {
            val replies = nativeReplies(
                "(set-option :produce-models true) (declare-const x Int) (assert (>= x 9)) $objective " +
                    "(check-sat) (get-value ((>= x 9))) (get-objectives)",
            ).filterNot { it.startsWith(";") }

            assertEquals(listOf("sat", "(((>= x 9) true))"), replies.take(2), objective)
            assertTrue(replies.last().endsWith(" $infinity))"), "$objective: $replies")
        }
    }

    @Test
    fun `incremental session should report an infimum that no model attains`() {
        val replies = nativeReplies(
            "(set-option :produce-models true) (declare-const x Real) (assert (> x 2.0)) (minimize x) " +
                "(check-sat) (get-value ((> x 2.0)))",
        )

        assertEquals(listOf("sat", "(((> x 2.0) true))"), replies.filterNot { it.startsWith(";") })
        assertTrue("; objectiveBound=2" in replies, "$replies")
        assertTrue("; optimizationStatus=unattained-infimum" in replies, "$replies")
    }

    @Test
    fun `incremental session should keep the unsat core of a script with an objective`() {
        val replies = nativeReplies(
            """
            (set-option :produce-unsat-cores true)
            (declare-const x Int)
            (assert (! (> x 3) :named above))
            (assert (! (< x 9) :named slack))
            (assert (! (< x 2) :named below))
            (minimize x)
            (check-sat)
            (get-unsat-core)
            """.trimIndent(),
        ).filterNot { it.startsWith(";") }

        assertEquals(listOf("unsat", "(above below)"), replies)
    }

    @Test
    fun `incremental session should leave later checks free of a popped objective`() {
        val replies = nativeReplies(
            """
            (declare-const x Int)
            (assert (>= x 0))
            (push 1)
            (minimize x)
            (check-sat)
            (pop 1)
            (assert (>= x 5))
            (check-sat)
            (get-objectives)
            (maximize (- 3 x))
            (check-sat)
            (get-objectives)
            """.trimIndent(),
        ).filterNot { it.startsWith(";") }

        assertEquals(listOf("sat", "sat", "(objectives)", "sat", "(objectives ((- 3 x) (- 2)))"), replies)
    }

    @Test
    fun `incremental session should keep its best model when neither it nor the fallback can finish`() {
        // Squares grow without a ray in any cell, so only the limits end the descent.
        val (fallbackCalls, replies) = runSession(
            "(set-option :produce-models true) (declare-const x Int) (minimize (- (* x x))) " +
                "(check-sat) (get-objectives) (get-value ((- (* x x))))",
            handoffLimits = SmtProbeLimits(maxDecisions = 1_000L, maxRefinements = 50),
        ) { SmtSessionResult("unknown") }
        val answers = replies.filterNot { it.startsWith(";") }

        assertEquals(1, fallbackCalls)
        assertEquals("sat", answers.first())
        assertEquals(answers[2].removePrefix("("), answers[1].removePrefix("(objectives "))
    }

    @Test
    fun `enumerating session should optimize itself and leave a satisfaction check to the fallback`() {
        val (fallbackCalls, replies) = runSession(
            """
            (declare-const x Int)
            (assert (or (>= x 5) (= x 3)))
            (check-sat)
            (push 1)
            (minimize x)
            (check-sat)
            (get-objectives)
            (pop 1)
            (check-sat)
            """.trimIndent(),
            enumerates = true,
        ) { SmtSessionResult("unknown") }

        assertEquals(2, fallbackCalls)
        assertEquals(
            listOf("unknown", "sat", "(objectives (x 3))", "unknown"), replies.filterNot { it.startsWith(";") },
        )
    }

    @Test
    fun `incremental session should take an objective beside a recursive definition`() {
        val replies = nativeReplies(
            """
            (declare-const y Int)
            (define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 1 (f (- x 1)))))
            (assert (= (f 1) y))
            (minimize y)
            (check-sat)
            (get-objectives)
            """.trimIndent(),
        ).filterNot { it.startsWith(";") }

        assertEquals(listOf("sat", "(objectives (y 1))"), replies)
    }

    @Test
    fun `leading session should prove an optimum over the bits of two words within its limits`() {
        val (fallbackCalls, replies) = runSession(
            """
            (declare-const x (_ BitVec 7))
            (declare-const y (_ BitVec 7))
            (assert (bvugt (bvand x y) (_ bv7 7)))
            (minimize (+ (ubv_to_int x) (ubv_to_int y)))
            (check-sat)
            (get-objectives)
            """.trimIndent(),
            handoffLimits = SmtProbeLimits(maxDecisions = 2_000L),
            leads = true,
        ) { error("the session must finish within its limits") }

        assertEquals(0, fallbackCalls)
        assertEquals(
            listOf("sat", "(objectives ((+ (ubv_to_int x) (ubv_to_int y)) 16))"),
            replies.filterNot { it.startsWith(";") },
        )
        assertTrue("; optimizationStatus=optimal" in replies, "$replies")
    }
}
