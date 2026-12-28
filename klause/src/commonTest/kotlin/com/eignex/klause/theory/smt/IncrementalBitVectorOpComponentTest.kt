package com.eignex.klause.theory.smt

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class IncrementalBitVectorOpComponentTest {
    @Test
    fun `lazy 256-bit multiplication and division check exact witnesses and refute mismatches`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(256)
            val a = s.declareConst("a", sort)
            val b = s.declareConst("b", sort)
            val prod = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.MUL, s.bvLiterals(a), s.bvLiterals(b)))
            val quot = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.UDIV, s.bvLiterals(a), s.bvLiterals(b)))
            val rem = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.UREM, s.bvLiterals(a), s.bvLiterals(b)))

            val valA = "0".repeat(250) + "100101"
            val valB = "0".repeat(252) + "0101"
            s.assertRootBitVectorEqual(a, s.bvConst(valA))
            s.assertRootBitVectorEqual(b, s.bvConst(valB))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("0".repeat(248) + "10111001", sat.model.bitVectorValue(prod))
            assertEquals("0".repeat(253) + "111", sat.model.bitVectorValue(quot))
            assertEquals("0".repeat(254) + "10", sat.model.bitVectorValue(rem))

            s.push(1)
            s.assertFormula(s.distinct(listOf(prod, s.bvConst("0".repeat(248) + "10111001"))))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)
        }
    }

    @Test
    fun `lazy bitvector ops match SMT-LIB signed division remainder modulo and overflow edge cases`() {
        val width = 32
        val modulus = BIG_ONE shl width
        val minSigned = BIG_ONE shl (width - 1)
        val minusOne = modulus - BIG_ONE
        val nine = bigIntOf(9L)
        val negSeven = modulus - bigIntOf(7L)
        val three = bigIntOf(3L)

        assertEquals(minusOne, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UDIV, nine, BIG_ZERO, width))
        assertEquals(nine, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UREM, nine, BIG_ZERO, width))
        assertEquals(minusOne, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SDIV, nine, BIG_ZERO, width))
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SDIV, minusOne, BIG_ZERO, width),
        )
        assertEquals(
            minSigned,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SDIV, minSigned, minusOne, width),
        )
        assertEquals(
            minusOne,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SREM, negSeven, three, width),
        )
        assertEquals(
            bigIntOf(2L),
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SMOD, negSeven, three, width),
        )
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UMULO, minSigned, bigIntOf(2L), width),
        )
        assertEquals(
            BIG_ZERO,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UMULO, three, bigIntOf(5L), width),
        )
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SMULO, minSigned, minusOne, width),
        )
    }

    @Test
    fun `lazy bitvector multiplication refutes impossible parity and solves constrained small factors`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(32)
            val x = s.declareConst("x", sort)
            val y = s.declareConst("y", sort)
            val prod = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.MUL, s.bvLiterals(x), s.bvLiterals(y)))

            s.push(1)
            val even = s.not(s.bvBits(x)[0])
            s.assertFormula(even)
            s.assertFormula(s.eq(prod, s.bvConst("0".repeat(29) + "111")))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)

            s.push(1)
            s.assertFormula(s.eq(x, s.bvConst("0".repeat(29) + "101")))
            s.assertFormula(s.eq(prod, s.bvConst("0".repeat(28) + "1111")))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("0".repeat(30) + "11", sat.model.bitVectorValue(y))
            s.pop(1)
        }
    }

    @Test
    fun `interrupted lazy blast resumes cleanly and solves on follow-up query`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(32)
            val x = s.declareConst("x", sort)
            val y = s.declareConst("y", sort)
            val prod = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.MUL, s.bvLiterals(x), s.bvLiterals(y)))

            s.push(1)
            s.assertFormula(s.eq(x, s.bvConst("0".repeat(29) + "101")))
            s.assertFormula(s.eq(prod, s.bvConst("0".repeat(21) + "10100000101")))

            var polls = 0
            val interrupted = s.checkSat(queryCancellation = ExecutionControl(Cancellation { ++polls > 1_000 }))
            assertIs<SmtTermCheckResult.Unknown>(interrupted)

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("0".repeat(23) + "100000001", sat.model.bitVectorValue(y))
            s.pop(1)
        }
    }
}
