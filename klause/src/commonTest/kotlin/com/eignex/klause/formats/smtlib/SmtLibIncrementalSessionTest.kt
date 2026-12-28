package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SmtLibIncrementalSessionTest {
    @Test
    fun `incremental session should solve QF_AUFLIRA push pop and get-value without snapshot fallback`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_AUFLIRA)
            (declare-const a (Array Int Int))
            (declare-const i Int)
            (declare-const j Int)
            (declare-fun f (Int) Int)
            (assert (= j (+ i 1)))
            (assert (= (select a j) 7))
            (push 1)
            (assert (not (= (select (store a i 99) j) 7)))
            (check-sat)
            (pop 1)
            (assert (= (f (select (store a i 99) j)) 12))
            (check-sat)
            (get-value ((select (store a i 99) j) (f 7)))
            """.trimIndent(),
        )

        assertEquals(listOf("unsat", "sat", "(((select (store a i 99) j) 7) ((f 7) 12))"), replies)
    }

    @Test
    fun `incremental session should produce native unsat core and unsat assumptions without fallback`() {
        val replies = nativeReplies(
            """
            (set-option :produce-unsat-cores true)
            (set-option :produce-unsat-assumptions true)
            (set-logic QF_UFLIA)
            (declare-const x Int)
            (declare-const y Int)
            (declare-fun f (Int) Int)
            (assert (! (= x 3) :named fix_x))
            (assert (! (= y 9) :named fix_y))
            (assert (! (distinct (f x) (f 3)) :named bad_unused_later))
            (push 1)
            (pop 1)
            (reset-assertions)
            (declare-const x Int)
            (declare-const y Int)
            (assert (! (>= x 10) :named x_ge_10))
            (assert (! (= y 5) :named y_eq_5))
            (check-sat-assuming ((>= y 0) (<= x 4)))
            (get-unsat-core)
            (get-unsat-assumptions)
            """.trimIndent(),
        )

        assertEquals(listOf("unsat", "(x_ge_10)", "((<= x 4))"), replies)
    }

    @Test
    fun `incremental session should preserve extensional array distinctness in get-model and get-value`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_AX)
            (declare-const a (Array Int Int))
            (declare-const b (Array Int Int))
            (assert (distinct a b))
            (check-sat)
            (get-value ((distinct a b)))
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "(((distinct a b) true))"), replies)
    }

    @Test
    fun `incremental session should fall back in unsupported scope and resume incremental mode after pop`() {
        val (fallbackCalls, replies) = repliesWithSatFallback(
            """
            (declare-const x Real)
            (assert (>= x 0.0))
            (push 1)
            (assert (= (exp x) 1.0))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (< x 0.0))
            (check-sat)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(1, fallbackCalls)
        assertEquals(listOf("sat", "unsat", "sat"), replies)
    }

    @Test
    fun `incremental session should evaluate define-fun and get-assignment under uninterpreted sorts`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-option :produce-assignments true)
            (set-logic QF_UF)
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-fun g (U) U)
            (define-fun same ((u U) (v U)) Bool (= u v))
            (assert (! (same a b) :named eq_ab))
            (assert (same (g a) (g b)))
            (check-sat)
            (get-assignment)
            (get-value ((= (g a) (g b))))
            """.trimIndent(),
        )

        assertEquals("sat", replies[0])
        assertEquals("((eq_ab true))", replies[1])
        assertTrue(replies[2].contains("true"))
    }

    @Test
    fun `incremental session should solve QF_AUFDTLIRA datatypes match testers and push pop without fallback`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-option :produce-unsat-cores true)
            (set-logic QF_AUFDTLIRA)
            (declare-datatype Option (par (T) ((none) (some (val T)))))
            (declare-const o (Option Int))
            (declare-const x Int)
            (assert (! ((_ is some) o) :named is_some))
            (assert (! (= (match o ((none 0) ((some v) (+ v 1)))) 10) :named match_eq))
            (assert (= x (val o)))
            (check-sat)
            (get-value (x o))
            (push 1)
            (assert (! (distinct x 9) :named bad_x))
            (check-sat)
            (get-unsat-core)
            (pop 1)
            (push 1)
            (declare-datatype Color ((red) (green)))
            (declare-const c1 Color)
            (declare-const c2 Color)
            (declare-const c3 Color)
            (assert (distinct c1 c2 c3))
            (check-sat)
            (pop 1)
            (push 1)
            (declare-datatype Color ((red) (green) (blue)))
            (declare-const c1 Color)
            (declare-const c2 Color)
            (declare-const c3 Color)
            (assert (distinct c1 c2 c3))
            (check-sat)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals("sat", replies[0])
        assertEquals("((x 9) (o ((as some (Option Int)) 9)))", replies[1])
        assertEquals("unsat", replies[2])
        assertTrue("bad_x" in replies[3])
        assertEquals("unsat", replies[4])
        assertEquals("sat", replies[5])
        assertEquals("sat", replies[6])
    }

    @Test
    fun `incremental session should solve bitvector datatypes natively without fallback`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_UFBVDT)
            (declare-const x Int)
            (assert (>= x 5))
            (push 1)
            (declare-datatype Packet ((packet (bits (_ BitVec 2)))))
            (declare-const p Packet)
            (assert (= (bits p) #b10))
            (check-sat)
            (get-value (p (bits p)))
            (pop 1)
            (push 1)
            (assert (<= x 3))
            (check-sat)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "((p (packet #b10)) ((bits p) #b10))", "unsat", "sat"), replies)
    }

    @Test
    fun `incremental session should solve QF_AUFBV arrays functions and bitvector arithmetic without fallback`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_AUFBV)
            (declare-const mem (Array (_ BitVec 8) (_ BitVec 8)))
            (declare-fun h ((_ BitVec 8)) (_ BitVec 8))
            (declare-const k (_ BitVec 8))
            (declare-const v (_ BitVec 8))
            (define-fun idx1 () (_ BitVec 8) (bvadd k #x01))
            (define-fun idx2 () (_ BitVec 8) (bvsub (bvadd k #x02) #x01))
            (assert (= v #x2a))
            (assert (= (h idx1) #x7f))
            (push 1)
            (assert (distinct (h idx2) #x7f))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (distinct (select (store mem idx1 v) idx2) #x2a))
            (check-sat)
            (pop 1)
            (assert (= (select (store mem idx1 v) (bvadd k #x03)) #x11))
            (check-sat)
            (get-value ((select (store mem idx1 v) idx2) (h idx2)))
            """.trimIndent(),
        )

        assertEquals(
            listOf(
                "unsat",
                "unsat",
                "sat",
                "(((select (store mem idx1 v) idx2) #b00101010) ((h idx2) #b01111111))",
            ),
            replies,
        )
    }

    @Test
    fun `incremental session should enforce finite bitvector datatype cardinality in QF_UFDTBV`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_UFDTBV)
            (declare-datatype Flag ((flag (tag (_ BitVec 1)))))
            (declare-const a Flag)
            (declare-const b Flag)
            (declare-const c Flag)
            (assert (distinct a b))
            (check-sat)
            (get-value ((distinct a b)))
            (push 1)
            (assert (distinct a b c))
            (check-sat)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "(((distinct a b) true))", "unsat", "sat"), replies)
    }

    @Test
    fun `incremental session should enforce finite bitvector array extensionality without fallback`() {
        val replies = nativeReplies(
            """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 2) (_ BitVec 4)))
            (declare-const b (Array (_ BitVec 2) (_ BitVec 4)))
            (assert (distinct a b))
            (assert (= (select a #b00) (select b #b00)))
            (assert (= (select a #b01) (select b #b01)))
            (assert (= (select a #b10) (select b #b10)))
            (push 1)
            (assert (= (select a #b11) (select b #b11)))
            (check-sat)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("unsat", "sat"), replies)
    }

    @Test
    fun `incremental session should evaluate bitvector indexed ops shifts overflow and int conversions`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_BVLIA)
            (declare-const x (_ BitVec 4))
            (declare-const y (_ BitVec 4))
            (declare-const n Int)
            (assert (= x (_ bv13 4)))
            (assert (= y (bvshl #x3 #x1)))
            (assert (= n (+ (ubv_to_int x) (sbv_to_int x))))
            (assert (= ((_ int_to_bv 4) (+ n 2)) (bvadd ((_ zero_extend 2) ((_ extract 3 2) x)) #x9)))
            (assert (= ((_ rotate_left 1) #b1001) #b0011))
            (assert (bvuaddo x y))
            (check-sat)
            (get-value (x y n))
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "((x #b1101) (y #b0110) (n 10))"), replies)
    }

    @Test
    fun `incremental session should interrupt wide bitvector lowering on logical poll limit`() {
        var armed = false
        var polls = 0
        val stop = ExecutionControl(Cancellation { armed && ++polls > 64 })
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        var interrupted = false
        try {
            SmtLibSession.forIncremental(
                fallbackSolve = {
                    fallbackCalls++
                    SmtSessionResult("sat")
                },
                respond = replies::add,
                cancellation = stop,
            ).use { session ->
                session.execute(
                    SExprReader("(set-logic QF_BV) (declare-const x (_ BitVec 32)) (declare-const y (_ BitVec 32))"),
                )
                armed = true
                session.execute(SExprReader("(assert (= (bvmul x y) (_ bv7 32))) (check-sat)"))
            }
        } catch (_: CancellationException) {
            interrupted = true
        }

        assertEquals(0, fallbackCalls)
        assertTrue(interrupted || replies.firstOrNull() == "unknown")
    }

    @Test
    fun `incremental session should preserve wrong constructor selectors and recursive acyclicity`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_DT)
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (declare-const a Nat)
            (declare-const b Nat)
            (assert (= (pred zero) (succ zero)))
            (assert (distinct a zero))
            (assert (distinct b zero))
            (assert (distinct a b))
            (check-sat)
            (get-value ((pred zero) (distinct a b)))
            (push 1)
            (assert (= a (succ (succ a))))
            (check-sat)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals("sat", replies[0])
        assertEquals("(((pred zero) (succ zero)) ((distinct a b) true))", replies[1])
        assertEquals("unsat", replies[2])
        assertEquals("sat", replies[3])
    }

    @Test
    fun `incremental session should ignore popped datatype selectors on subsequent checkSat`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (push 1)
            (declare-datatype Box ((box (field Int))))
            (declare-const x Box)
            (assert (= (field x) 1))
            (check-sat)
            (get-value ((field x)))
            (pop 1)
            (declare-const y Int)
            (assert (= y 2))
            (check-sat)
            (get-value (y))
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "(((field x) 1))", "sat", "((y 2))"), replies)
    }

    @Test
    fun `incremental session should decline non-uniform polymorphic recursion cleanly to fallback`() {
        val (fallbackCalls, replies) = repliesWithSatFallback(
            """
            (declare-datatype D (par (T) ((nil) (cons (tail (D (Array T T)))))))
            (push 1)
            (declare-const x (D Bool))
            (assert (= x (as nil (D Bool))))
            (check-sat)
            (pop 1)
            (declare-const k Int)
            (assert (= k 7))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(1, fallbackCalls)
        assertEquals(listOf("sat", "sat"), replies)
    }

    @Test
    fun `incremental session should decline mutual non-uniform polymorphic recursion cleanly to fallback`() {
        val (fallbackCalls, replies) = repliesWithSatFallback(
            """
            (declare-datatypes ((A 1) (B 1)) (
                (par (T) ((a0) (a1 (b (B (Array T T))))))
                (par (T) ((b0) (b1 (a (A T)))))
            ))
            (push 1)
            (declare-const r (A Int))
            (assert (= r (as a0 (A Int))))
            (check-sat)
            (pop 1)
            (declare-const k Int)
            (assert (= k 3))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(1, fallbackCalls)
        assertEquals(listOf("sat", "sat"), replies)
    }

    @Test
    fun `incremental session should lower deep let chains iteratively without fallback`() {
        val depth = 2500
        val body = buildString {
            repeat(depth) { i ->
                val prev = if (i == 0) "x" else "v${i - 1}"
                append("(let ((v$i (+ $prev 1))) ")
            }
            append("(= v${depth - 1} ${depth + 5})")
            repeat(depth) { append(')') }
        }
        val script = """
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert $body)
            (check-sat)
            (get-value (x))
        """.trimIndent()

        val replies = nativeReplies(script)

        assertEquals(listOf("sat", "((x 5))"), replies)
    }

    @Test
    fun `incremental session should memoize diamond nullary define-fun chains`() {
        val depth = 40
        val defs = buildString {
            appendLine("(define-fun d0 () Int (+ x 1))")
            for (i in 1..depth) {
                appendLine("(define-fun d$i () Int (ite (= d${i - 1} 0) d${i - 1} d${i - 1}))")
            }
        }
        val script = """
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-const x Int)
            $defs
            (assert (= d$depth 7))
            (check-sat)
            (get-value (x))
        """.trimIndent()

        val replies = nativeReplies(script)

        assertEquals(listOf("sat", "((x 6))"), replies)
    }

    @Test
    fun `incremental session should interrupt during lowering instead of falling back`() {
        val depth = 500
        val chain = buildString {
            repeat(depth) { i ->
                val prev = if (i == 0) "x" else "v${i - 1}"
                append("(let ((v$i (+ $prev 1))) ")
            }
            append("(= v${depth - 1} $depth)")
            repeat(depth) { append(')') }
        }
        var armed = false
        var polls = 0
        val stop = ExecutionControl(Cancellation { armed && ++polls > 250 })
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        var interrupted = false
        try {
            SmtLibSession.forIncremental(
                fallbackSolve = {
                    fallbackCalls++
                    SmtSessionResult("sat")
                },
                respond = replies::add,
                cancellation = stop,
            ).use { session ->
                session.execute(SExprReader("(set-logic QF_LIA) (declare-const x Int)"))
                armed = true
                session.execute(SExprReader("(assert $chain) (check-sat)"))
            }
        } catch (_: CancellationException) {
            interrupted = true
        }

        assertEquals(0, fallbackCalls)
        assertTrue(interrupted || replies.firstOrNull() == "unknown")
    }

    @Test
    fun `incremental session should render get-model with define-fun and datatypes after solve deadline expires`() {
        val script = """
            (set-option :produce-models true)
            (set-logic QF_DTLIA)
            (declare-datatype Box ((box (val Int))))
            (declare-const b Box)
            (declare-const x Int)
            (define-fun next ((v Int)) Int (+ v 1))
            (assert (! (= (next x) 5) :named eq5))
            (assert (= (val b) x))
            (check-sat)
            (get-model)
        """.trimIndent()
        var expired = false
        val replies = ArrayList<String>()
        SmtLibSession.forIncremental(
            fallbackSolve = { error("snapshot fallback must not run") },
            respond = { line ->
                replies.add(line)
                if (line == "sat") expired = true
            },
            cancellation = ExecutionControl(Cancellation { expired }),
        ).use { it.execute(SExprReader(script)) }

        assertEquals(2, replies.size)
        assertEquals("sat", replies[0])
        assertTrue("(define-fun x () Int 4)" in replies[1], replies[1])
        assertTrue("(define-fun b () Box (box 4))" in replies[1], replies[1])
    }

    @Test
    fun `incremental session should satisfy equated stores with distinct base arrays in QF_AX`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_AX)
            (declare-sort Index 0)
            (declare-sort Element 0)
            (declare-const a1 (Array Index Element))
            (declare-const a2 (Array Index Element))
            (declare-const i1 Index)
            (declare-const v1 Element)
            (assert (= (store a1 i1 v1) (store a2 i1 v1)))
            (assert (distinct a1 a2))
            (check-sat)
            (get-value ((= (store a1 i1 v1) (store a2 i1 v1)) (distinct a1 a2)))
            (push 1)
            (assert (= (select a1 i1) (select a2 i1)))
            (check-sat)
            (pop 1)
            """.trimIndent(),
        )

        assertEquals(
            listOf(
                "sat",
                "(((= (store a1 i1 v1) (store a2 i1 v1)) true) ((distinct a1 a2) true))",
                "unsat",
            ),
            replies,
        )
    }

    @Test
    fun `incremental lowering should cache repeated function definition applications`() {
        val script = buildString {
            appendLine("(set-logic QF_UF)")
            appendLine("(declare-const p Bool)")
            appendLine("(define-fun f0 ((x Bool)) Bool x)")
            for (i in 1..18) {
                appendLine("(define-fun f$i ((x Bool)) Bool (and (f${i - 1} x) (f${i - 1} x)))")
            }
            appendLine("(assert (f18 p))")
            appendLine("(check-sat)")
            appendLine("(assert (not p))")
            appendLine("(check-sat)")
        }
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 10_000L }, WorkMeter { work += it })
        val replies = ArrayList<String>()
        SmtLibSession.forIncremental(
            fallbackSolve = { error("snapshot fallback must not run") },
            respond = replies::add,
            cancellation = control,
        ).use { it.execute(SExprReader(script)) }

        assertEquals(listOf("sat", "unsat"), replies)
    }

    @Test
    fun `incremental session should fold root bitvector equalities across let and push pop`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_AUFBV)
            (declare-const c (_ BitVec 8))
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (declare-const flag Bool)
            (assert (let ((z (bvmul x c)))
              (and (= c #x05)
                   (= y (ite flag z (bvadd x c))))))
            (push 1)
            (assert flag)
            (assert (= x #x03))
            (check-sat)
            (get-value (y))
            (pop 1)
            (push 1)
            (assert (not flag))
            (assert (= x #x03))
            (check-sat)
            (get-value (y))
            (pop 1)
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "((y #b00001111))", "sat", "((y #b00001000))"), replies)
    }

    @Test
    fun `incremental session should allow declaring array function names outside array logics`() {
        val replies = nativeReplies(
            """
            (set-logic QF_UF)
            (declare-const select Bool)
            (assert select)
            (assert (not select))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("unsat"), replies)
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
        val (fallbackCalls, replies) = repliesWithSatFallback(
            """
            (set-logic QF_UFNRA)
            (declare-fun f (Real) Real)
            (declare-const x Real)
            (push 1)
            (assert (= (* x x) 2.0))
            (assert (>= x 0.0))
            (assert (= (f x) 1.0))
            (check-sat)
            (pop 1)
            (assert (= x 3.0))
            (assert (= (* x x) 9.0))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(1, fallbackCalls)
        assertEquals(listOf("sat", "sat"), replies)
    }

    @Test
    fun `incremental session should defer wide 256-bit bvmul and bvudiv without eager clause explosion`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_UFDTBV)
            (declare-datatype Box ((box (val (_ BitVec 256)))))
            (declare-fun f ((_ BitVec 256)) (_ BitVec 256))
            (declare-const x (_ BitVec 256))
            (declare-const y (_ BitVec 256))
            (declare-const b Box)
            (assert (= (val b) (bvmul x y)))
            (assert (= (f (bvudiv x y)) (bvurem x y)))
            (assert (= x (_ bv23 256)))
            (assert (= y (_ bv5 256)))
            (check-sat)
            (get-value ((val b) (bvudiv x y) (bvurem x y)))
            (push 1)
            (assert (distinct (val b) (_ bv115 256)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (= (bvmul x #x${"f".repeat(64)}) (bvneg x)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (= (bvmul x (_ bv18446744073709551615 256)) (bvneg x)))
            (check-sat)
            (pop 1)
            """.trimIndent(),
        )

        assertEquals("sat", replies[0])
        assertEquals("unsat", replies[2])
        assertEquals("sat", replies[3])
        assertEquals("unsat", replies[4])
    }

    @Test
    fun `incremental session should lower root disjunctions implications and distinct directly across push and pop`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-option :produce-unsat-cores true)
            (set-logic QF_UFDT)
            (declare-sort U 0)
            (declare-datatype Color ((red) (green) (blue)))
            (declare-const u0 U)
            (declare-const u1 U)
            (declare-const u2 U)
            (declare-const u3 U)
            (declare-const c Color)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert (distinct u0 u1 u2 u3))
            (assert (=> p (or ((_ is red) c) ((_ is blue) c))))
            (assert (not (and p ((_ is red) c))))
            (assert (ite p q (not q)))
            (assert p)
            (check-sat)
            (get-value (c q))
            (push 1)
            (assert (! (= u0 u3) :named eq_u0_u3))
            (check-sat)
            (get-unsat-core)
            (pop 1)
            (push 1)
            (assert (! (not (= c blue)) :named not_blue))
            (check-sat)
            (get-unsat-core)
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals("sat", replies[0])
        assertEquals("((c blue) (q true))", replies[1])
        assertEquals("unsat", replies[2])
        assertEquals("(eq_u0_u3)", replies[3])
        assertEquals("unsat", replies[4])
        assertEquals("(not_blue)", replies[5])
        assertEquals("sat", replies[6])
    }

    private fun nativeReplies(script: String): List<String> {
        val (fallbackCalls, replies) = runSession(script) { error("snapshot fallback must not run for this script") }
        assertEquals(0, fallbackCalls)
        return replies
    }

    private fun repliesWithSatFallback(script: String): Pair<Int, List<String>> =
        runSession(script) { SmtSessionResult("sat") }

    private fun runSession(script: String, fallback: () -> SmtSessionResult): Pair<Int, List<String>> {
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        SmtLibSession.forIncremental(
            fallbackSolve = {
                fallbackCalls++
                fallback()
            },
            respond = replies::add,
        ).use { it.execute(SExprReader(script)) }
        return fallbackCalls to replies
    }
}
