package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtTermCheckResult
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtIncrementalBitVectorsTest {
    @Test
    fun `rolling gate cache reuses repeated bit gates across distinct words after cache limit is reached`() {
        SmtTermSession().use { s ->
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = {},
                bail = { error("unexpected bail") },
                gateCacheLimit = 16,
                eagerClauseBudget = 100_000L,
            )
            val sort = SmtTermSort.BitVector(8)
            val mask = s.declareConst("mask", sort)
            repeat(3) { i ->
                val filler = s.declareConst("filler_$i", sort)
                bv.applyOperator("bvand", listOf(filler, mask))
            }

            val u = s.declareConst("u", sort)
            val v = s.declareConst("v", sort)
            val first = bv.applyOperator("bvand", listOf(u, v))
            val clausesAfterFirst = s.permanentClauseCount

            // Rotate both operands so wordOpCache misses while every bit pair hits the rolling AND gate cache.
            val uRot = bv.applyIndexedOperator("rotate_left", listOf("1"), listOf(u))
            val vRot = bv.applyIndexedOperator("rotate_left", listOf("1"), listOf(v))
            val second = bv.applyOperator("bvand", listOf(uRot, vRot))
            val clausesAfterSecond = s.permanentClauseCount

            assertEquals(clausesAfterFirst, clausesAfterSecond)
            val firstBits = s.bvLiterals(first)
            val secondBits = s.bvLiterals(second)
            for (i in firstBits.indices) {
                assertEquals(firstBits[(i + 7) % 8], secondBits[i])
            }
        }
    }

    @Test
    fun `word operators defer to lazy component once eager clause budget is reached`() {
        SmtTermSession().use { s ->
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = {},
                bail = { error("unexpected bail") },
                eagerClauseBudget = 64L,
            )
            val sort = SmtTermSort.BitVector(16)
            val x = s.declareConst("x", sort)
            val y = s.declareConst("y", sort)
            val flag = s.declareConst("flag", SmtTermSort.Bool)

            val sum = bv.applyOperator("bvadd", listOf(x, y))
            val diff = bv.applyOperator("bvsub", listOf(sum, y))
            val neg = bv.applyOperator("bvneg", listOf(y))
            val xored = bv.applyOperator("bvxor", listOf(x, y))
            val anded = bv.applyOperator("bvand", listOf(x, y))
            val ored = bv.applyOperator("bvor", listOf(x, y))
            val nanded = bv.applyOperator("bvnand", listOf(x, y))
            val shifted = bv.applyOperator("bvshl", listOf(x, y))
            val chosen = bv.ite(flag, sum, diff)
            val ult = bv.applyOperator("bvult", listOf(y, x))
            val comp = bv.applyOperator("bvcomp", listOf(diff, x))

            assertTrue(
                s.permanentClauseCount <= 128L,
                "expected bounded permanent clauses, got ${s.permanentClauseCount}",
            )

            s.assertRootBitVectorEqual(x, bv.parseHexLiteral("#x0015"))
            s.assertRootBitVectorEqual(y, bv.parseHexLiteral("#x0003"))
            s.assertFormula(flag)
            s.assertFormula(ult)
            s.assertRootBitVectorEqual(comp, bv.parseBinaryLiteral("#b1"))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("0000000000011000", sat.model.bitVectorValue(sum))
            assertEquals("0000000000010101", sat.model.bitVectorValue(diff))
            assertEquals("1111111111111101", sat.model.bitVectorValue(neg))
            assertEquals("0000000000010110", sat.model.bitVectorValue(xored))
            assertEquals("0000000000000001", sat.model.bitVectorValue(anded))
            assertEquals("0000000000010111", sat.model.bitVectorValue(ored))
            assertEquals("1111111111111110", sat.model.bitVectorValue(nanded))
            assertEquals("0000000010101000", sat.model.bitVectorValue(shifted))
            assertEquals("0000000000011000", sat.model.bitVectorValue(chosen))

            s.push(1)
            s.assertFormula(s.distinct(listOf(chosen, bv.parseHexLiteral("#x0018"))))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)
        }
    }

    @Test
    fun `constant masks and constant shifts fold without permanent clauses past eager budget`() {
        SmtTermSession().use { s ->
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = {},
                bail = { error("unexpected bail") },
                eagerClauseBudget = 0L,
            )
            val sort = SmtTermSort.BitVector(16)
            val x = s.declareConst("x", sort)
            val clausesBefore = s.permanentClauseCount

            val masked = bv.applyOperator("bvand", listOf(x, bv.parseHexLiteral("#x00ff")))
            val ored = bv.applyOperator("bvor", listOf(masked, bv.parseHexLiteral("#x0f00")))
            val flipped = bv.applyOperator("bvxor", listOf(ored, bv.parseHexLiteral("#x000f")))
            val shl = bv.applyOperator("bvshl", listOf(flipped, bv.parseHexLiteral("#x0004")))
            val lshr = bv.applyOperator("bvlshr", listOf(shl, bv.parseHexLiteral("#x0004")))
            val ashr = bv.applyOperator("bvashr", listOf(x, bv.parseHexLiteral("#x0008")))

            assertEquals(clausesBefore, s.permanentClauseCount)

            s.assertRootBitVectorEqual(x, bv.parseHexLiteral("#x8035"))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("0000111100111010", sat.model.bitVectorValue(lshr))
            assertEquals("1111111110000000", sat.model.bitVectorValue(ashr))
        }
    }

    @Test
    fun `wide indexed bitvector numerals unpack exact bits in MSB order`() {
        SmtTermSession().use { s ->
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = {},
                bail = { error("unexpected bail") },
            )
            val width = 260
            val value = (BIG_ONE shl 259) + (BIG_ONE shl 128) + (BIG_ONE shl 63) + BIG_ONE
            val term = bv.parseIndexedLiteral("bv$value", width.toString())
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())

            val expected = CharArray(width) { idx ->
                val bit = width - 1 - idx
                if (bit == 0 || bit == 63 || bit == 128 || bit == 259) '1' else '0'
            }.concatToString()
            assertEquals(expected, sat.model.bitVectorValue(term))
        }
    }

    @Test
    fun `constant multiplication folds powers of two negated powers and dense wide constants`() {
        SmtTermSession().use { s ->
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = {},
                bail = { error("unexpected bail") },
                eagerClauseBudget = 200_000L,
            )
            val width = 128
            val widthText = width.toString()
            val sort = SmtTermSort.BitVector(width)
            val x = s.declareConst("x", sort)
            val twoPow65 = bv.parseIndexedLiteral("bv${BIG_ONE shl 65}", widthText)
            val negFourVal = (BIG_ONE shl width) - (BIG_ONE shl 2)
            val denseNegThreeVal = (BIG_ONE shl width) - (BIG_ONE shl 1) - BIG_ONE
            val negFour = bv.parseIndexedLiteral("bv$negFourVal", widthText)
            val denseNegThree = bv.parseIndexedLiteral("bv$denseNegThreeVal", widthText)
            val mulPow2 = bv.applyOperator("bvmul", listOf(x, twoPow65))
            val mulNeg4 = bv.applyOperator("bvmul", listOf(x, negFour))
            val mulDense = bv.applyOperator("bvmul", listOf(x, denseNegThree))

            s.assertRootBitVectorEqual(x, bv.parseIndexedLiteral("bv11", widthText))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())

            val expectedPow2 = (BIG_ONE shl 65) + (BIG_ONE shl 66) + (BIG_ONE shl 68)
            val expectedNeg4 = (BIG_ONE shl width) - (BIG_ONE shl 5) - (BIG_ONE shl 3) - (BIG_ONE shl 2)
            val expectedDense = (BIG_ONE shl width) - (BIG_ONE shl 5) - BIG_ONE
            assertEquals(expectedPow2.toString(), sat.model.bitVectorValue(mulPow2).toBigIntFromBits())
            assertEquals(expectedNeg4.toString(), sat.model.bitVectorValue(mulNeg4).toBigIntFromBits())
            assertEquals(expectedDense.toString(), sat.model.bitVectorValue(mulDense).toBigIntFromBits())
        }
    }

    @Test
    fun `constant unsigned division and remainder fold powers of two on wide bitvectors`() {
        SmtTermSession().use { s ->
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = {},
                bail = { error("unexpected bail") },
                eagerClauseBudget = 0L,
            )
            val width = 128
            val widthText = width.toString()
            val x = s.declareConst("x", SmtTermSort.BitVector(width))
            val four = bv.parseIndexedLiteral("bv${BIG_ONE shl 2}", widthText)
            val divPow2 = bv.applyOperator("bvudiv", listOf(x, four))
            val remPow2 = bv.applyOperator("bvurem", listOf(x, four))

            s.assertRootBitVectorEqual(x, bv.parseIndexedLiteral("bv11", widthText))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())

            assertEquals("2", sat.model.bitVectorValue(divPow2).toBigIntFromBits())
            assertEquals("3", sat.model.bitVectorValue(remPow2).toBigIntFromBits())
        }
    }

    @Test
    fun `constant multiplication polls cancellation on wide dense multipliers`() {
        SmtTermSession().use { s ->
            var armed = false
            var polls = 0
            val bv = SmtIncrementalBitVectors(
                termSession = s,
                poll = { if (armed && ++polls >= 32) throw CancellationException("cancelled") },
                bail = { error("unexpected bail") },
                eagerClauseBudget = 0L,
            )
            val width = 512
            val x = s.declareConst("x", SmtTermSort.BitVector(width))
            val dense = bv.parseBinaryLiteral("#b" + "1".repeat(width - 2) + "01")

            armed = true
            assertFailsWith<CancellationException> {
                bv.applyOperator("bvmul", listOf(x, dense))
            }
        }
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
    fun `repeated incremental int_to_bv conversions reuse the lowered bit vector`() {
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

    private fun String.toBigIntFromBits(): String {
        val words = LongArray((length + BV_WORD_MASK) ushr BV_WORD_SHIFT)
        var topWord = -1
        for (i in indices) {
            if (this[length - 1 - i] == '1') {
                val w = i ushr BV_WORD_SHIFT
                words[w] = words[w] or (1L shl (i and BV_WORD_MASK))
                topWord = w
            }
        }
        return packBigIntMagnitudeWords(words, topWord + 1) {}.toString()
    }
}
