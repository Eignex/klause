package com.eignex.klause.formats.smtlib

import kotlin.test.Test
import kotlin.test.assertEquals

class SmtLibIncrementalSessionBitVectorTest {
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
    fun `incremental session should defer wide 80-bit bvmul and bvudiv without eager clause explosion`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_UFDTBV)
            (declare-datatype Box ((box (val (_ BitVec 80)))))
            (declare-fun f ((_ BitVec 80)) (_ BitVec 80))
            (declare-const x (_ BitVec 80))
            (declare-const y (_ BitVec 80))
            (declare-const b Box)
            (assert (= (val b) (bvmul x y)))
            (assert (= (f (bvudiv x y)) (bvurem x y)))
            (assert (= x (_ bv23 80)))
            (assert (= y (_ bv5 80)))
            (check-sat)
            (get-value ((val b) (bvudiv x y) (bvurem x y)))
            (push 1)
            (assert (distinct (val b) (_ bv115 80)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (= (bvmul x #x${"f".repeat(20)}) (bvneg x)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (= (bvmul x (_ bv18446744073709551615 80)) (bvneg x)))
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
    fun `incremental session should defer wide 256-bit variable shifts soundly across push and pop`() {
        val replies = nativeReplies(
            """
            (set-option :produce-models true)
            (set-logic QF_AUFBV)
            (declare-const arr (Array (_ BitVec 256) (_ BitVec 256)))
            (declare-fun h ((_ BitVec 256)) (_ BitVec 256))
            (declare-const x (_ BitVec 256))
            (declare-const s (_ BitVec 256))
            (assert (= (select arr (bvshl x s)) (h (bvlshr x s))))
            (assert (= x (_ bv20 256)))
            (assert (= s (_ bv2 256)))
            (check-sat)
            (get-value ((bvshl x s) (bvlshr x s) (bvashr (bvneg x) s)))
            (push 1)
            (assert (distinct (bvshl x s) (_ bv80 256)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (distinct (bvlshr x s) (_ bv5 256)))
            (check-sat)
            (pop 1)
            """.trimIndent(),
        )

        assertEquals("sat", replies[0])
        assertEquals("unsat", replies[2])
        assertEquals("unsat", replies[3])
    }

    @Test
    fun `incremental session should name the bounds on a word that refute its high bits`() {
        val replies = nativeReplies(
            """
            (set-option :produce-unsat-cores true)
            (set-logic QF_BVLIA)
            (declare-const w (_ BitVec 4))
            (assert (! (>= (ubv_to_int w) 12) :named high))
            (assert (! (<= (ubv_to_int w) 14) :named slack))
            (assert (! (= ((_ extract 3 2) w) #b10) :named low))
            (check-sat)
            (get-unsat-core)
            """.trimIndent(),
        )

        assertEquals(listOf("unsat", "(high low)"), replies)
    }
}
