package com.eignex.klause.theory.smt

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class IndicatorComparisonsTest {
    @Test
    fun `a bound on a sum of bits should force the bits it needs without a decision`() {
        SmtTermSession().use { s ->
            val bits = s.bvBits(s.declareConst("w", SmtTermSort.BitVector(4)))
            val sum = s.add(bits.mapIndexed { i, bit -> s.ite(bit, s.intConst(1L shl i), s.intConst(0)) })
            s.assertFormula(s.not(s.le(sum, s.intConst(11))))
            s.assertFormula(s.or(listOf(s.not(bits[3]), s.not(bits[2]))))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat(maxDecisions = 0))
        }
    }

    @Test
    fun `an equality over a sum of bits should fix every bit without a decision`() {
        SmtTermSession().use { s ->
            val bits = s.bvBits(s.declareConst("w", SmtTermSort.BitVector(4)))
            val sum = s.add(bits.mapIndexed { i, bit -> s.ite(bit, s.intConst(1L shl i), s.intConst(0)) })
            s.assertFormula(s.eq(sum, s.intConst(5)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertEquals(listOf(true, false, true, false), bits.map { sat.model.boolValue(it) })
            assertEquals(bigIntOf(5L), sat.model.intValue(sum))
        }
    }

    @Test
    fun `an equality that the common factor of its weights excludes should be refuted without a decision`() {
        SmtTermSession().use { s ->
            val flags = List(3) { s.declareConst("p$it", SmtTermSort.Bool) }
            val sum = s.add(flags.mapIndexed { i, flag -> s.ite(flag, s.intConst(6L * (i + 1)), s.intConst(0)) })
            s.assertFormula(s.eq(sum, s.intConst(15)))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat(maxDecisions = 0))
        }
    }

    @Test
    fun `a bound on choices between any two constants should force the choices`() {
        SmtTermSession().use { s ->
            val (p, q) = List(2) { s.declareConst("p$it", SmtTermSort.Bool) }
            val first = s.ite(p, s.intConst(7), s.intConst(3))
            val second = s.ite(s.not(q), s.intConst(4), s.intConst(-2))
            s.assertFormula(s.lt(s.add(listOf(first, second)), s.intConst(2)))

            val model = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0)).model

            assertFalse(model.boolValue(p))
            assertTrue(model.boolValue(q))
            assertEquals(bigIntOf(-2L), model.intValue(second))
        }
    }

    @Test
    fun `a sum of bits and an integer should agree with a bound on the bits alone`() {
        SmtTermSession().use { s ->
            val bits = s.bvBits(s.declareConst("w", SmtTermSort.BitVector(4)))
            val sum = s.add(bits.mapIndexed { i, bit -> s.ite(bit, s.intConst(1L shl i), s.intConst(0)) })
            val rest = s.declareConst("n", SmtTermSort.Int)
            s.assertFormula(s.eq(s.add(listOf(sum, rest)), s.intConst(20)))
            s.assertFormula(s.le(rest, s.intConst(8)))
            s.assertFormula(s.le(sum, s.intConst(12)))

            val model = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat()).model

            assertEquals(listOf(false, false, true, true), bits.map { model.boolValue(it) })
            assertEquals(bigIntOf(8L), model.intValue(rest))
        }
    }

    @Test
    fun `a bound on a word wider than a machine word should force its high bits`() {
        SmtTermSession().use { s ->
            val bits = s.bvBits(s.declareConst("w", SmtTermSort.BitVector(80)))
            val sum = s.add(bits.mapIndexed { i, bit -> s.ite(bit, s.intConst(BIG_ONE shl i), s.intConst(0)) })
            s.assertFormula(s.ge(sum, s.intConst((BIG_ONE shl 79) + (BIG_ONE shl 78))))
            s.assertFormula(s.or(listOf(s.not(bits[79]), s.not(bits[78]))))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat(maxDecisions = 0))
        }
    }

    @Test
    fun `a popped bound on a sum of bits should leave later bounds free`() {
        SmtTermSession().use { s ->
            val bits = s.bvBits(s.declareConst("w", SmtTermSort.BitVector(4)))
            val sum = s.add(bits.mapIndexed { i, bit -> s.ite(bit, s.intConst(1L shl i), s.intConst(0)) })
            s.assertFormula(s.or(listOf(s.not(bits[3]), s.not(bits[2]))))
            s.push()
            s.assertFormula(s.ge(sum, s.intConst(12)))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat(maxDecisions = 0))
            s.pop()
            s.assertFormula(s.le(sum, s.intConst(7)))
            s.assertFormula(s.ge(sum, s.intConst(7)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertEquals(bigIntOf(7L), sat.model.intValue(sum))
        }
    }
}
