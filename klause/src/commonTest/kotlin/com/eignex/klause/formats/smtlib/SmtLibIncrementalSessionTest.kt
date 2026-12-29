package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLibIncrementalSessionTest {
    // Four pigeons do not fit three holes, which one decision does not show.
    private val pigeons = buildString {
        appendLine("(declare-const n Int) (assert (< 0 n 9))")
        for (pigeon in 0 until 4) {
            for (hole in 0 until 3) {
                appendLine("(declare-const p_${pigeon}_$hole Bool)")
            }
            appendLine("(assert (or p_${pigeon}_0 p_${pigeon}_1 p_${pigeon}_2))")
        }
        for (hole in 0 until 3) {
            for (first in 0 until 4) {
                for (second in first + 1 until 4) {
                    appendLine("(assert (or (not p_${first}_$hole) (not p_${second}_$hole)))")
                }
            }
        }
    }

    @Test
    fun `leading session should answer a single linear query without fallback`() {
        val (fallbackCalls, replies) = runSession(
            "(set-option :produce-models true) (set-logic QF_LIA) (declare-const x Int) (assert (< 2 x 4)) " +
                "(check-sat) (get-value (x))",
            leads = true,
        ) { error("snapshot fallback must not run for this script") }

        assertEquals(0, fallbackCalls)
        assertEquals(listOf("sat", "((x 3))"), replies)
    }

    @Test
    fun `leading session should leave a query that exhausts its limits to the fallback solver`() {
        val replies = ArrayList<String>()
        var fallbackCalls = 0
        SmtLibSession.forIncremental(
            handoffLimits = SmtProbeLimits(maxDecisions = 1L),
            fallbackSolve = { snapshot ->
                fallbackCalls++
                val source = snapshot.parse().admit().model
                assertIs<SolveResult.Unsat>(BacktrackSolver(source.bake()).solve(BacktrackParams(randomSeed = 0)))
                SmtSessionResult("unsat")
            },
            respond = replies::add,
            leads = true,
        ).use { it.execute(SExprReader("$pigeons (check-sat)")) }

        assertEquals(1, fallbackCalls)
        assertEquals(listOf("unsat"), replies)
    }

    @Test
    fun `persistent session should decide linear checks without the limits of a leading one`() {
        val (fallbackCalls, replies) = runSession(
            "$pigeons (push 1) (check-sat) (pop 1) (check-sat)",
            handoffLimits = SmtProbeLimits(maxDecisions = 1L),
        ) { error("snapshot fallback must not run for this script") }

        assertEquals(0, fallbackCalls)
        assertEquals(listOf("unsat", "unsat"), replies)
    }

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
        val replies = repliesWithUnknownFallback(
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

        assertEquals(listOf("unknown", "unsat", "sat"), replies)
    }

    @Test
    fun `incremental session should resume with the global declarations of an unsupported scope after pop`() {
        val replies = repliesWithUnknownFallback(
            """
            (set-option :global-declarations true)
            (declare-const x Real)
            (push 1)
            (assert (= (exp x) 1.0))
            (declare-const y Real)
            (check-sat)
            (pop 1)
            (assert (< x y))
            (assert (< y x))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("unknown", "unsat"), replies)
    }

    @Test
    fun `incremental session should keep global declarations across reset-assertions without fallback`() {
        val replies = nativeReplies(
            """
            (set-option :global-declarations true)
            (declare-const x Int)
            (push 1)
            (define-fun above ((y Int)) Bool (> x y))
            (assert (above 3))
            (assert (< x 4))
            (check-sat)
            (reset-assertions)
            (assert (above 3))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("unsat", "sat"), replies)
    }

    @Test
    fun `incremental session should know the names that a value query introduced`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (declare-const x Int)
            (assert (= x 3))
            (check-sat)
            (get-value ((! (> x 2) :named large)))
            (assert (not large))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "(((! (> x 2) :named large) true))", "unsat"), replies)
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
    fun `incremental session should decline mutual non-uniform polymorphic recursion cleanly to fallback`() {
        val replies = repliesWithUnknownFallback(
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

        assertEquals(listOf("unknown", "sat"), replies)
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
    fun `incremental session should decide a recursive definition without fallback`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (declare-const y Int)
            (define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ 1 (f (- x 1)))))
            (assert (= (f 1) y))
            (check-sat)
            (get-value (y (f 3)))
            (assert (distinct y 1))
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "((y 1) ((f 3) 3))", "unsat"), replies)
    }

    @Test
    fun `incremental session should read a quoted Boolean constant as the constant`() {
        val replies = nativeReplies("(declare-const p Bool) (assert (= p |true|)) (assert (not p)) (check-sat)")

        assertEquals(listOf("unsat"), replies)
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

    @Test
    fun `incremental session should keep sat for partial operations across scopes and assumptions`() {
        val replies = nativeReplies(
            """
            (set-logic QF_UFDTLIA)
            (declare-datatype Box ((none) (some (value Int))))
            (declare-const b Box)
            (declare-const x Int)
            (declare-fun f (Box) Int)
            (assert (= b none))
            (assert (= (value b) 7))
            (push 1)
            (assert (= (div x 0) 5))
            (check-sat-assuming ((! (= (f b) (div x 0)) :named same) (= (f none) 5)))
            (pop 1)
            (check-sat)
            """.trimIndent(),
        )

        assertEquals(listOf("sat", "sat"), replies)
    }

    @Test
    fun `value query should name a term over an abstract value until its model ends`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (declare-sort U 0)
            (declare-const a U)
            (check-sat)
            (get-value ((! (= a (as @val0 U)) :named same)))
            (get-value (same))
            (check-sat)
            (get-value ((= a a)))
            (declare-const same Bool)
            (check-sat)
            """.trimIndent(),
        )

        val named = "(((! (= a (as @val0 U)) :named same) true))"
        assertEquals(listOf("sat", named, "((same true))", "sat", "(((= a a) true))", "sat"), replies)
    }

    @Test
    fun `value query name should outlive the model when its term only shadows a model name`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (declare-sort U 0)
            (declare-const a U)
            (check-sat)
            (get-value ((! (= a (as @val0 U)) :named same)))
            (get-value ((! (let ((same true)) same) :named independent)))
            (check-sat)
            (get-value (independent))
            """.trimIndent(),
        )

        assertEquals("((independent true))", replies.last())
    }
}
