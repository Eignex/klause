package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtTermCheckResult
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import kotlin.test.Test
import kotlin.test.assertEquals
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
}
