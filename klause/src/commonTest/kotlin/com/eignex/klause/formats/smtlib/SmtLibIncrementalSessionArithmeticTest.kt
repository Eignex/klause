package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtProbeLimits
import kotlin.test.Test
import kotlin.test.assertEquals

class SmtLibIncrementalSessionArithmeticTest {
    @Test
    fun `incremental session should solve real products whatever name the logic has`() {
        for (logic in listOf("QF_NRA", "QF_NRAT", "NRA")) {
            val replies = nativeReplies(
                """
                (set-logic $logic)
                (declare-const x Real)
                (assert (= (* x x) 9.0))
                (push 1)
                (assert (= x 4.0))
                (check-sat)
                (pop 1)
                (assert (= x 3.0))
                (check-sat)
                """.trimIndent(),
            )

            assertEquals(listOf("unsat", "sat"), replies, logic)
        }
    }

    @Test
    fun `incremental session should solve QF_UFDTNIA with datatypes products div mod and 256-bit constants`() {
        val mod256 = "115792089237316195423570985008687907853269984665640564039457584007913129639936"
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-option :produce-unsat-cores true)
            (set-logic QF_UFDTNIA)
            (declare-datatype Pair ((mkPair (fst Int) (snd Int))))
            (declare-fun hash (Int) Int)
            (declare-const p Pair)
            (declare-const x Int)
            (declare-const y Int)
            (declare-const MAX256 Int)
            (assert (= MAX256 $mod256))
            (assert (= (fst p) x))
            (assert (= (snd p) y))
            (assert (>= x 2))
            (assert (>= y 2))
            (assert (= (* x y) 12))
            (assert (= (mod (+ x MAX256) MAX256) x))
            (assert (= (hash (fst p)) 77))
            (check-sat)
            (get-value ((* x y) (hash x) ((_ divisible 2) (* x y))))
            (push 1)
            (assert (! (distinct (hash x) 77) :named bad_hash))
            (check-sat)
            (get-unsat-core)
            (pop 1)
            (push 1)
            (assert (= x 5))
            (check-sat)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals("sat", replies[0])
        assertEquals("(((* x y) 12) ((hash x) 77) (((_ divisible 2) (* x y)) true))", replies[1])
        assertEquals("unsat", replies[2])
        assertEquals("(bad_hash)", replies[3])
        assertEquals("unsat", replies[4])
        assertEquals("sat", replies[5])
    }

    @Test
    fun `incremental session should handle Euclidean div mod abs to_int is_int power and div by zero`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_UFNIRA)
            (declare-const a Int)
            (declare-const b Int)
            (declare-const q Int)
            (declare-const r Int)
            (declare-const z Real)
            (assert (= a (- 7)))
            (assert (= b 3))
            (assert (= q (div a b)))
            (assert (= r (mod a b)))
            (assert (= (abs a) 7))
            (assert (= (div a 0) 42))
            (assert (= (mod a 0) 9))
            (assert (= (to_int z) 3))
            (assert (not (is_int z)))
            (assert (= (^ b 3) 27))
            (check-sat)
            (get-value (q r (div (- 7) 0) (mod (- 7) 0) ((_ divisible 3) (+ a 1)) ((_ divisible 3) a)))
            (push 1)
            (assert (distinct (div (- 7) 0) 42))
            (check-sat)
            (pop 1)
            """.trimIndent(),
        )

        assertEquals("sat", replies[0])
        assertEquals(
            "((q (- 3)) (r 2) ((div (- 7) 0) 42) ((mod (- 7) 0) 9) " +
                "(((_ divisible 3) (+ a 1)) true) (((_ divisible 3) a) false))",
            replies[1],
        )
        assertEquals("unsat", replies[2])
    }

    @Test
    fun `incremental session should take powers with large exponents without fallback`() {
        val replies = nativeReplies(
            """
            (declare-const x Int)
            (assert (= (^ 2 128) 340282366920938463463374607431768211456))
            (check-sat)
            (assert (< (^ x 128) 0))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "unsat"), replies)
    }

    @Test
    fun `incremental session should solve QF_AUFNIA with variable divisor and let constants`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_AUFNIA)
            (declare-const arr (Array Int Int))
            (declare-const a Int)
            (declare-const b Int)
            (assert (= a 17))
            (assert (= b 5))
            (assert (= (select arr (let ((k (+ 2 3))) (* k 2))) (div a b)))
            (check-sat)
            (get-value ((select arr 10) (mod a b)))
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "(((select arr 10) 3) ((mod a b) 2))"), replies)
    }

    @Test
    fun `incremental session should preserve cached nonlinear definition semantics after pop`() {
        val replies = nativeReplies(
            """
            (set-logic QF_NIA)
            (declare-const x Int)
            (define-fun sq () Int (* x x))
            (push 1)
            (assert (= sq 4))
            (pop 1)
            (assert (= x 3))
            (assert (= sq 4))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("unsat"), replies)
    }

    @Test
    fun `incremental session should coerce div mod and to_int results in Real-valued contexts`() {
        val replies = nativeReplies(
            """
            (set-logic QF_UFLIRA)
            (declare-fun f (Real) Bool)
            (assert (f (div 4 2)))
            (assert (f (mod 7 3)))
            (assert (f (to_int 2.5)))
            (push 1)
            (assert (not (f 2.0)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (not (f 1.0)))
            (check-sat)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("unsat", "unsat", "sat"), replies)
    }

    @Test
    fun `incremental session should fall back to snapshot solver when nonlinear linearization stalls`() {
        val (fallbackCalls, replies) = runSession(
            """
            (set-logic QF_UFNRA)
            (declare-fun f (Real) Real)
            (declare-const x Real)
            (push 1)
            (assert (= (* x x) 2.0))
            (assert (>= x 1.0))
            (assert (= (f x) 1.0))
            (check-sat)
            (pop 1)
            (assert (= x 3.0))
            (assert (= (* x x) 9.0))
            (check-sat)
            """.trimIndent(),
            handoffLimits = SmtProbeLimits(maxRefinements = 4),
        ) { SmtSessionResult("unknown") }

        assertEquals(1, fallbackCalls)
        assertEquals(listOf("unknown", "sat"), replies)
    }
}
