package com.eignex.klause.formats.smtlib

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SmtLibIncrementalSessionTest {
    @Test
    fun `incremental session should solve QF_AUFLIRA push pop and get-value without snapshot fallback`() {
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        val session = SmtLibSession.forIncremental(
            fallbackSolve = {
                fallbackCalls++
                error("snapshot fallback must not run for supported ground QF_AUFLIRA queries")
            },
            respond = replies::add,
        )
        session.use {
            it.execute(
                SExprReader(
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
                ),
            )
        }
        assertEquals(0, fallbackCalls)
        assertEquals(listOf("unsat", "sat", "(((select (store a i 99) j) 7) ((f 7) 12))"), replies)
    }

    @Test
    fun `incremental session should produce native unsat core and unsat assumptions without fallback`() {
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        val session = SmtLibSession.forIncremental(
            fallbackSolve = {
                fallbackCalls++
                error("snapshot fallback must not run for native incremental unsat core")
            },
            respond = replies::add,
        )
        session.use {
            it.execute(
                SExprReader(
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
                ),
            )
        }
        assertEquals(0, fallbackCalls)
        assertEquals(listOf("unsat", "(x_ge_10)", "((<= x 4))"), replies)
    }

    @Test
    fun `incremental session should preserve extensional array distinctness in get-model and get-value`() {
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        val session = SmtLibSession.forIncremental(
            fallbackSolve = {
                fallbackCalls++
                error("snapshot fallback must not run for QF_AX")
            },
            respond = replies::add,
        )
        session.use {
            it.execute(
                SExprReader(
                    """
                    (set-option :produce-models true)
                    (set-logic QF_AX)
                    (declare-const a (Array Int Int))
                    (declare-const b (Array Int Int))
                    (assert (distinct a b))
                    (check-sat)
                    (get-value ((distinct a b)))
                    """.trimIndent(),
                ),
            )
        }
        assertEquals(0, fallbackCalls)
        assertEquals(listOf("sat", "(((distinct a b) true))"), replies)
    }

    @Test
    fun `incremental session should fall back in unsupported scope and resume incremental mode after pop`() {
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        val session = SmtLibSession.forIncremental(
            fallbackSolve = {
                fallbackCalls++
                SmtSessionResult("sat")
            },
            respond = replies::add,
        )
        session.use {
            it.execute(
                SExprReader(
                    """
                    (declare-const x Int)
                    (assert (>= x 2))
                    (push 1)
                    (assert (= (* x x) 4))
                    (check-sat)
                    (pop 1)
                    (push 1)
                    (assert (<= x 1))
                    (check-sat)
                    (pop 1)
                    (check-sat)
                    """.trimIndent(),
                ),
            )
        }
        assertEquals(1, fallbackCalls)
        assertEquals(listOf("sat", "unsat", "sat"), replies)
    }

    @Test
    fun `incremental session should evaluate define-fun and get-assignment under uninterpreted sorts`() {
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        val session = SmtLibSession.forIncremental(
            fallbackSolve = {
                fallbackCalls++
                error("snapshot fallback must not run for QF_UF")
            },
            respond = replies::add,
        )
        session.use {
            it.execute(
                SExprReader(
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
                ),
            )
        }
        assertEquals(0, fallbackCalls)
        assertEquals("sat", replies[0])
        assertEquals("((eq_ab true))", replies[1])
        assertTrue(replies[2].contains("true"))
    }

    @Test
    fun `incremental session should fall back for scoped datatypes and resume after pop`() {
        var fallbackCalls = 0
        val replies = ArrayList<String>()
        val session = SmtLibSession.forIncremental(
            fallbackSolve = {
                fallbackCalls++
                SmtSessionResult("sat")
            },
            respond = replies::add,
        )
        session.use {
            it.execute(
                SExprReader(
                    """
                    (declare-const x Int)
                    (assert (>= x 5))
                    (push 1)
                    (declare-datatype Color ((red) (green)))
                    (declare-const c Color)
                    (assert (match c ((red false) (green true))))
                    (check-sat)
                    (pop 1)
                    (push 1)
                    (assert (<= x 3))
                    (check-sat)
                    (pop 1)
                    (check-sat)
                    """.trimIndent(),
                ),
            )
        }
        assertEquals(1, fallbackCalls)
        assertEquals(listOf("sat", "unsat", "sat"), replies)
    }
}
